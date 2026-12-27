module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_09Rule003PowerOfTrinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.conditions F' rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.result rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rubi04_01_09Rule003PowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.body rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewriting] at hc'
  simp only [rubi04_01_09Rule003PowerOfTrinomialInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule003PowerOfTrinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.heads rubi04_01_09Rule003PowerOfTrinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.heads]) rubi04_01_09Rule003PowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule003PowerOfTrinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule003PowerOfTrinomialInSinRewriting]))

theorem rubi04_01_09Rule004PowerOfTrinomialInCosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.conditions F' rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.result rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule004PowerOfTrinomialInCosRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rubi04_01_09Rule004PowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.body rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule004PowerOfTrinomialInCosRewriting] at hc'
  simp only [rubi04_01_09Rule004PowerOfTrinomialInCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule004PowerOfTrinomialInCosRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule004PowerOfTrinomialInCosRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule004PowerOfTrinomialInCosRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule004PowerOfTrinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.heads rubi04_01_09Rule004PowerOfTrinomialInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule004PowerOfTrinomialInCosRewriting.heads]) rubi04_01_09Rule004PowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule004PowerOfTrinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule004PowerOfTrinomialInCosRewriting]))

theorem rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.conditions F' rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.sin ((d + (e * x)))) (m)) * h5

theorem rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting] at hc'
  simp only [rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.heads rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting.heads]) rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting]))

theorem rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.conditions F' rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.cos ((d + (e * x)))) (m)) * h5

theorem rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting] at hc'
  simp only [rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.heads rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting.heads]) rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting]))

theorem rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.conditions F' rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.cos ((d + (e * x)))) (m)) * h5

theorem rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting] at hc'
  simp only [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.heads rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.heads]) rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting]))

theorem rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.conditions F' rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.sin ((d + (e * x)))) (m)) * h5

theorem rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting] at hc'
  simp only [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.heads rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.heads]) rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting]))

theorem rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.conditions F' rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

theorem rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting] at hc'
  simp only [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.heads rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.heads]) rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting]))

theorem rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.conditions F' rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

theorem rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting] at hc'
  simp only [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.heads rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.heads]) rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting]))

theorem rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.conditions F' rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

theorem rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting] at hc'
  simp only [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.heads rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.heads]) rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting]))

theorem rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.conditions F' rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

theorem rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting] at hc'
  simp only [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.heads rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.heads]) rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting]))

theorem rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.conditions rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.conditions F' rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.result rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2)) n
      := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.sin ((d + (e * x)))))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.sin ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.sin ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (I.cos (d + (e * x)) * (e * 1))) +
      (c * (2 * I.sin ((d + (e * x))) ^ 1 * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (I.cos (d + (e * x)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.sin ((d + (e * x)))))) * h5

theorem rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.conditions rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.body rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting] at hc'
  simp only [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)).const_mul
        (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.heads rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.heads]) rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting]))

theorem rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.conditions rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.conditions F' rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.result rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2)) n
      := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.cos ((d + (e * x)))))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.cos ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.cos ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (-I.sin (d + (e * x)) * (e * 1))) +
      (c * (2 * I.cos ((d + (e * x))) ^ 1 * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (-I.sin (d + (e * x)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.cos ((d + (e * x)))))) * h5

theorem rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.conditions rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.body rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting] at hc'
  simp only [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)).const_mul
        (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.heads rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.heads]) rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting]))

end OSR.Rubi
