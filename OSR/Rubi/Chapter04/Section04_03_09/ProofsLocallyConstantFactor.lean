module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.3.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_09Rule003PowerOfTrinomialInTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.conditions rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.conditions F' rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.result rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_09Rule003PowerOfTrinomialInTanRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.tan L.fn hd rfl
  have hx : P.powDefined (I.tan ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.tan ((d + (e * x)))) (2 * n + -1) = P.pow (I.tan ((d + (e * x)))) n * P.pow
      (I.tan ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) + (c * P.pow (I.tan ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) + (c *
      ((2 * n) * P.pow (I.tan ((d + (e * x)))) ((2 * n) + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))))) (w' :=
      ((2 * c) * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.tan ((d + (e * x)))) n = y, P.pow (I.tan ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rubi04_03_09Rule003PowerOfTrinomialInTanRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.conditions rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.body rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_09Rule003PowerOfTrinomialInTanRewriting] at hc'
  simp only [rubi04_03_09Rule003PowerOfTrinomialInTanRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule003PowerOfTrinomialInTanRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule003PowerOfTrinomialInTanRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule003PowerOfTrinomialInTanRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_03_09Rule003PowerOfTrinomialInTanRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_09Rule003PowerOfTrinomialInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.heads rubi04_03_09Rule003PowerOfTrinomialInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_09Rule003PowerOfTrinomialInTanRewriting.heads]) rubi04_03_09Rule003PowerOfTrinomialInTanRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_09Rule003PowerOfTrinomialInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_09Rule003PowerOfTrinomialInTanRewriting]))

theorem rubi04_03_09Rule004PowerOfTrinomialInCotRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.conditions rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.conditions F' rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.result rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rubi04_03_09Rule004PowerOfTrinomialInCotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.conditions rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.body rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting] at hc'
  simp only [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cotangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_09Rule004PowerOfTrinomialInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.heads rubi04_03_09Rule004PowerOfTrinomialInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_09Rule004PowerOfTrinomialInCotRewriting.heads]) rubi04_03_09Rule004PowerOfTrinomialInCotRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_09Rule004PowerOfTrinomialInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_09Rule004PowerOfTrinomialInCotRewriting]))

theorem rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.conditions rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.conditions F' rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.result rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.tan L.fn hd rfl
  have hx : P.powDefined (I.tan ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.tan ((d + (e * x)))) (2 * n + -1) = P.pow (I.tan ((d + (e * x)))) n * P.pow
      (I.tan ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) + (c * P.pow (I.tan ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) + (c *
      ((2 * n) * P.pow (I.tan ((d + (e * x)))) ((2 * n) + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))))) (w' :=
      ((2 * c) * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.tan ((d + (e * x)))) n = y, P.pow (I.tan ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

theorem rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.conditions rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.body rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting] at hc'
  simp only [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.heads rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.heads]) rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting]))

theorem rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.conditions rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.conditions F' rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.result rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

theorem rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.conditions rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.body rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting] at hc'
  simp only [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cotangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.heads rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting.heads]) rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting]))

theorem rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.conditions rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.conditions F' rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.result rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.tan L.fn hd rfl
  have hx : P.powDefined (I.tan ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.tan ((d + (e * x)))) (2 * n + -1) = P.pow (I.tan ((d + (e * x)))) n * P.pow
      (I.tan ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) + (c * P.pow (I.tan ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) + (c *
      ((2 * n) * P.pow (I.tan ((d + (e * x)))) ((2 * n) + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))))) (w' :=
      ((2 * c) * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.tan ((d + (e * x)))) n = y, P.pow (I.tan ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

theorem rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.conditions rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.body rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting] at hc'
  simp only [rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.heads rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting.heads]) rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting]))

theorem rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.conditions rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.conditions F' rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.result rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

theorem rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.conditions rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.body rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting] at hc'
  simp only [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.power (E := E) (n := (env "n")) (hasNonzeroDerivativeNear_cotangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.heads rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting.heads]) rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting]))

theorem rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.conditions rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.conditions F' rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.result rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.tan L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2)) n
      := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.tan ((d + (e * x)))))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.tan ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.tan ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))) +
      (c * (2 * I.tan ((d + (e * x))) ^ 1 * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))))
      (w' := ((2 * c) * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.tan ((d + (e * x)))))) * h5

theorem rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.conditions rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.body rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting] at hc'
  simp only [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.heads rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.heads]) rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting]))

theorem rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.conditions rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.conditions F' rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.result rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.cot L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .cot ((d + (e * x))))) +
      (c * (I.fn .cot ((d + (e * x)))) ^ 2)) n := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.fn .cot ((d + (e * x))))) +
      (c * (I.fn .cot ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .cot ((d + (e * x))))) + (c * (I.fn .cot ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .cot ((d + (e * x))))) + (c * (I.fn .cot ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))) +
      (c * (2 * I.fn .cot ((d + (e * x))) ^ 1 * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .cot ((d + (e * x)))))) * h5

theorem rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.conditions rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.body rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting] at hc'
  simp only [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_cotangent (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.heads rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.heads]) rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting]))

end OSR.Rubi
