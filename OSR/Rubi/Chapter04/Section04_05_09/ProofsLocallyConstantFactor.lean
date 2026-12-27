module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.5.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_09Rule003PowerOfTrinomialInSecRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.conditions rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.conditions F' rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.result rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.sec L.fn hd rfl
  have hx : P.powDefined (I.fn .sec ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .sec ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .sec ((d + (e * x)))) n *
      P.pow (I.fn .sec ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n) + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .sec ((d + (e * x)))) n = y, P.pow (I.fn .sec ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rubi04_05_09Rule003PowerOfTrinomialInSecRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.conditions rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.body rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting] at hc'
  simp only [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_09Rule003PowerOfTrinomialInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.heads rubi04_05_09Rule003PowerOfTrinomialInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.heads]) rubi04_05_09Rule003PowerOfTrinomialInSecRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_09Rule003PowerOfTrinomialInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting]))

theorem rubi04_05_09Rule004PowerOfTrinomialInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.conditions rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.conditions F' rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.result rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_09Rule004PowerOfTrinomialInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .csc (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.csc L.fn hd rfl
  have hx : P.powDefined (I.fn .csc ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .csc ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .csc ((d + (e * x)))) n *
      P.pow (I.fn .csc ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n) + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .csc ((d + (e * x)))) n = y, P.pow (I.fn .csc ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rubi04_05_09Rule004PowerOfTrinomialInCscRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.conditions rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.body rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_09Rule004PowerOfTrinomialInCscRewriting] at hc'
  simp only [rubi04_05_09Rule004PowerOfTrinomialInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule004PowerOfTrinomialInCscRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule004PowerOfTrinomialInCscRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule004PowerOfTrinomialInCscRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_05_09Rule004PowerOfTrinomialInCscRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_09Rule004PowerOfTrinomialInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.heads rubi04_05_09Rule004PowerOfTrinomialInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_09Rule004PowerOfTrinomialInCscRewriting.heads]) rubi04_05_09Rule004PowerOfTrinomialInCscRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_09Rule004PowerOfTrinomialInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_09Rule004PowerOfTrinomialInCscRewriting]))

theorem rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.conditions rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.conditions F' rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.result rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.sec L.fn hd rfl
  have hx : P.powDefined (I.fn .sec ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .sec ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .sec ((d + (e * x)))) n *
      P.pow (I.fn .sec ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n) + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .sec ((d + (e * x)))) n = y, P.pow (I.fn .sec ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .sec ((d + (e * x)))) (m)) * h5

theorem rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.conditions rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.body rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting] at hc'
  simp only [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.heads rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.heads]) rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting]))

theorem rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.conditions rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.conditions F' rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.result rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .csc (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.csc L.fn hd rfl
  have hx : P.powDefined (I.fn .csc ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .csc ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .csc ((d + (e * x)))) n *
      P.pow (I.fn .csc ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n) + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .csc ((d + (e * x)))) n = y, P.pow (I.fn .csc ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .csc ((d + (e * x)))) (m)) * h5

theorem rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.conditions rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.body rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting] at hc'
  simp only [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.heads rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting.heads]) rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting]))

theorem rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.conditions rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.conditions F' rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.result rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.sec L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .sec ((d + (e * x))))) +
      (c * (I.fn .sec ((d + (e * x)))) ^ 2)) n := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.fn .sec ((d + (e * x))))) +
      (c * (I.fn .sec ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .sec ((d + (e * x))))) + (c * (I.fn .sec ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .sec ((d + (e * x))))) + (c * (I.fn .sec ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))) +
      (c * (2 * I.fn .sec ((d + (e * x))) ^ 1 * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) *
      (e * 1)))))) (w' := ((2 * c) * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))
      u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .sec ((d + (e * x)))))) * h5

theorem rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.conditions rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.body rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting] at hc'
  simp only [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.heads rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.heads]) rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting]))

theorem rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.conditions rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.conditions F' rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.result rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .csc (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.csc L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .csc ((d + (e * x))))) +
      (c * (I.fn .csc ((d + (e * x)))) ^ 2)) n := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.fn .csc ((d + (e * x))))) +
      (c * (I.fn .csc ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .csc ((d + (e * x))))) + (c * (I.fn .csc ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .csc ((d + (e * x))))) + (c * (I.fn .csc ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) *
      (e * 1))) + (c * (2 * I.fn .csc ((d + (e * x))) ^ 1 *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))))
      (w' := ((2 * c) * ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1)))) u0 w0
      e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .csc ((d + (e * x)))))) * h5

theorem rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.conditions rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.body rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting] at hc'
  simp only [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.heads rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.heads]) rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting]))

end OSR.Rubi
