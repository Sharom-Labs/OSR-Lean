module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) (by
    obtain ⟨_, ⟨n, h⟩, hr⟩ := hc
    exact ⟨n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.result
      rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) (by
    obtain ⟨_, _, ⟨n, h⟩, hr⟩ := hc
    exact ⟨n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q, q2, ⟨i, hi⟩, hc⟩ := hc
  obtain ⟨h1', h2⟩ := hF
  have u0' := L.pow.ne_zero _ _ h1'
  have h1 : P.powDefined (d + e * x) p := by
    have := L.pow.shift_defined _ _ (1 - i) h1'
    rwa [show m + ((1 - i : ℤ) : 𝕜) = p by push_cast; linear_combination hi] at this
  have h6 := L.pow.pow_add_int (d + e * x) p (i - 1) u0'
  rw [show p + ((i - 1 : ℤ) : 𝕜) = m by push_cast; linear_combination -hi] at h6
  have h7 : P.powDefined (d + e * x) (m + -1 * p) ∧ P.pow (d + e * x) (m + -1 * p) =
      (d + e * x) ^ (i - 1) := by
    rw [show m + -1 * p = ((i - 1 : ℤ) : 𝕜) by push_cast; linear_combination hi]
    exact ⟨L.pow.int_defined _ _ u0', L.pow.pow_int _ _⟩
  have e0 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) u0 v0 e0 (show c * e * (3 * x ^ 2) = e *
      (a + b * x + c * x ^ 2) + (d + e * x) * (b + c * (2 * x ^ 1)) by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  obtain ⟨-, q, q2, ⟨i, hi⟩, -⟩ := hc
  have h1 := L.pow.shift_defined _ _ (1 - i) hx.1
  rw [show m + ((1 - i : ℤ) : ℝ) = p by push_cast; linear_combination hi] at h1
  exact powDefined_of_eq_product_real h1 hx.2 (by linear_combination (-x) * q - x ^ 2 * q2)

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (c) * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := (c * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * x))) (m)) * h5

theorem rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (c) * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := (c * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * x))) (m)) * h5

theorem rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.conditions rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.body F'
      [((.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a"))
        (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "c")) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.conditions F' rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.result rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((4 * a * c) + ((-1) * b ^ 2)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have kp : (((b) ^ 2 + ((((-1) * 4) * a) * c))) ≠ 0 := fun h => kn (by linear_combination -h)
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹) *
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((a + (b * x)) + (c * (x) ^ 2))) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) = ((((((-1) * a) * c) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) + (((((-1) * b) * c) * x) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) + ((((-1) * (c) ^ 2) * (x) ^ 2) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * x)) + (c * (x) ^ 2))) (p) *
      (P.pow (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) (p))⁻¹ * P.pow
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) (p) = P.pow
      (((a + (b * x)) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b) ^ 2 + ((((-1) * 4) * a) * c)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination ((d + (e * x)))⁻¹ * h5

theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.heads rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.heads], fun E _ => rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < ((4 * env "a" * env "c") + ((-1) * env "b" ^ 2)) *
      (env "c")⁻¹ := by
    obtain ⟨q1, q2⟩ := hc
    exact q1.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have k0 : ((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹ ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((4 * a * c) + ((-1) * b ^ 2)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have kp : (((b) ^ 2 + ((((-1) * 4) * a) * c))) ≠ 0 := fun h => kn (by linear_combination -h)
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹) *
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) := by
    rw [show ((4 * a * c) + ((-1) * b ^ 2)) = -(((b) ^ 2 + ((((-1) * 4) * a) * c))) by ring]
    generalize hD : ((b) ^ 2 + ((((-1) * 4) * a) * c)) = D at *
    field_simp
    ring
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.conditions rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.body rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hc'
  simp only [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_trinomial (((-1) * (env "a") * (env "c")) *
        ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹)
        (b := ((-1) * (env "b") * (env "c")) * ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹)
        (c := ((-1) * (env "c") ^ 2) * ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹) (by
      slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.heads rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.heads]) rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting]))

theorem rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "p")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "p" = p at *
  have q1 := hc
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by
    simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u1n v00n x0 (by
    try simp only [w1]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    simp only [w1, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (m) = yv1 at *
    generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting] at hv ⊢,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "p")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "p" = p at *
  have q1 := hc
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by
    simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u1n v00n x0 (by
    try simp only [w1]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    simp only [w1, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (m) = yv1 at *
    generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting] at hv ⊢,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.conditions rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.var "x"))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.conditions F' rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.result rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have dx0 : P.powDefined x (2)⁻¹ := by grind
  have x0 := L.pow.ne_zero _ _ dx0
  have rx := L.root_of_half _ _ 1 dx0 (by norm_num)
  have a0 : PowerEquals P x (2)⁻¹ (I.root x 2) := ⟨dx0, L.pow_half _ x0⟩
  have na0 := a0.ne_zero L
  have dv00 : P.powDefined ((b + (c * x))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((b + (c * x))) ((2)⁻¹) (I.root ((b + (c * x))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    all_goals try generalize I.root x 2 = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((b * x) + (c * (x) ^ 2))) 2 := by grind
  have u0n : ((b * x) + (c * (x) ^ 2)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P (((b * x) + (c * (x) ^ 2))) ((2)⁻¹) (I.root (((b * x) + (c * (x) ^ 2))) 2)
      := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try generalize I.root x 2 = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root x 2 = y0 at *
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root u0b 2 = yv1 at *
    try obtain rfl := sq0
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.conditions rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.body rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hc'
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.heads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting.heads]) rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewriting]))

theorem rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.conditions rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.var "x"))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.conditions F' rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.result rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have dx0 : P.powDefined x (2)⁻¹ := by grind
  have x0 := L.pow.ne_zero _ _ dx0
  have rx := L.root_of_half _ _ 1 dx0 (by norm_num)
  have a0 : PowerEquals P x (2)⁻¹ (I.root x 2) := ⟨dx0, L.pow_half _ x0⟩
  have na0 := a0.ne_zero L
  have dv00 : P.powDefined ((b + (c * x))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((b + (c * x))) ((2)⁻¹) (I.root ((b + (c * x))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    all_goals try generalize I.root x 2 = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((b * x) + (c * (x) ^ 2))) 2 := by grind
  have u0n : ((b * x) + (c * (x) ^ 2)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P (((b * x) + (c * (x) ^ 2))) ((2)⁻¹) (I.root (((b * x) + (c * (x) ^ 2))) 2)
      := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try generalize I.root x 2 = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root x 2 = y0 at *
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root u0b 2 = yv1 at *
    try obtain rfl := sq0
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.conditions rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.body rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.heads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting.heads]) rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting]))

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1))))), (.var "m")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
        (.var "x"))) (.pow (.var "d") (.int (-1)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (d + (e * x)) = d * ((1 + ((e * x) * (d)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  have sc1 : (a + (c * (x) ^ 2)) = a * (((1 + ((e * x) * (d)⁻¹))) *
      (((d + (((-1) * e) * x)) * (d)⁻¹))) := by
    field_simp
    first
      | ring1
      | linear_combination (1) * q1
      | linear_combination (-1) * q1
      | linear_combination (1) * q2
      | linear_combination (-1) * q2
      | linear_combination (1) * q3
      | linear_combination (-1) * q3
      | linear_combination (1) * q4
      | linear_combination (-1) * q4
      | linear_combination (1) * q5
      | linear_combination (-1) * q5
      | linear_combination (1) * q6
      | linear_combination (-1) * q6
      | linear_combination (1) * q7
      | linear_combination (-1) * q7
      | linear_combination (1) * q8
      | linear_combination (-1) * q8
      | grind
  obtain ⟨sk1, sg1⟩ := L.take_conjugates J (a := 1) (z := ((e * x) * (d)⁻¹)) (p := p) (.inr J.one)
      (by ring1) (by
      first | ring1 | (field_simp; done) | (field_simp; ring1) | grind) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc1 (by grind) (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 (-1) ((m + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sd1, se1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := a) (p := p) (q := p) 1 0 (1) ((p + 1))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sp0, se_0⟩ := L.alg.add ((1 + ((e * x) * (d)⁻¹))) (m) (p) (by grind) (by grind)
  rw [sg0, sg1]
  simp only [se0, se1, se_0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)
      (P.pow (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  have d2 := v00.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_e : e ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((d + (((-1) * e) * x)) * (d)⁻¹) = (d * (a)⁻¹) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) :=
      by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((a * d * e))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((d + (((-1) * e) * x)) * (d)⁻¹)) (p)
      (P.pow (((d + (((-1) * e) * x)) * (d)⁻¹)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : (((((-1) * e) * 1) * (d)⁻¹)) * (((d + (((-1) * e) * x)) * (d)⁻¹))⁻¹ =
      (((c * 1) * (e)⁻¹)) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))⁻¹ := logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have pb0 : (d + (((-1) * e) * x)) ≠ 0 := fun h => (L.pow.ne_zero _ (p) (by grind) :
      ((d + (((-1) * e) * x)) * (d)⁻¹) ≠ 0) (by rw [h, zero_mul])
  have t0 : ((((-1) * e) * 1)) * ((d + (((-1) * e) * x)))⁻¹ = (((((-1) * e) * 1) * (d)⁻¹)) *
      (((d + (((-1) * e) * x)) * (d)⁻¹))⁻¹ := by
    first | (field_simp; done) | (field_simp; ring1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0 + ((p + 1)) * t0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((d + (((-1) * e) * x)) * (d)⁻¹) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w4 ⊢
    generalize ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) = v0b at *
    try simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have ha : (∃ j : ℤ, p = j) ∨ 0 < a := q3
  have k1 : a + c * x ^ 2 = a * ((1 + e * x * d⁻¹) * ((d + -1 * e * x) * d⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination x ^ 2 * q1
  obtain ⟨hD, hE⟩ := powDefined_conjugate_factors_real (E := E) (s := 2) two_pos ha (by field_simp; ring) k1
    (by grind)
  have k2 : d + e * x = d * (1 + e * x * d⁻¹) := by
    field_simp
  have hn := powDefined_of_mul_of_int_or_pos_real (E := E) (p := m) (by grind) q2 k2
  have k3 : ((d + -1 * e * x) * d⁻¹) = d * a⁻¹ * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hV : (∃ j : ℤ, p = j) ∨ 0 < d * a⁻¹ := by
    rcases ha with h | h
    · exact .inl h
    · exact hk1.imp id fun h1 => mul_pos h1 (inv_pos.2 h)
  have hv := powDefined_of_mul_of_int_or_pos_real (E := E) hE hV k3
  exact ⟨hn, hD, hE, hv⟩

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "e")) * ((env "d"))⁻¹) (by grind)).const_add
        ((env "d") * ((env "d"))⁻¹)).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c") * ((env "e"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]))

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1))))), (.var "m")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (d + (e * x)) = d * ((1 + ((e * x) * (d)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 (-1) ((m + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  rw [sg0]
  simp only [se0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined ((1 + ((e * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((e * x) * (d)⁻¹))) (p) (P.pow ((1 + ((e * x) * (d)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((e * x) * (d)⁻¹))) (m) := by grind
  have v01 : PowerEquals P ((1 + ((e * x) * (d)⁻¹))) (m) (P.pow ((1 + ((e * x) * (d)⁻¹))) (m)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v01.add L v00).congr (b := (m + p)) (by push_cast; ring)
  have d3 := v01.1
  have dv10 : P.powDefined (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)
      (P.pow (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L v10n (1)).add L v10).congr (b := (p + 1))
      (by push_cast; ring)
  have d5 := v10.1
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_e : e ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (a + (c * (x) ^ 2)) = (d) * ((1 + ((e * x) * (d)⁻¹))) *
      (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) := by
    first | done | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((d * e))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a + (c * (x) ^ 2))) (p) (P.pow ((a + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((c * (2 * x ^ 1 * 1))) * ((a + (c * (x) ^ 2)))⁻¹ = (((e * 1) * (d)⁻¹)) *
      ((1 + ((e * x) * (d)⁻¹)))⁻¹ + (((c * 1) * (e)⁻¹)) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))⁻¹ :=
      logDeriv_of_eq_const_mul_product (k := d) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) ((-1) * ((d * e))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w7 ⊢
    generalize (1 + ((e * x) * (d)⁻¹)) = v0b at *
    generalize ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) = v1b at *
    try simp only [w1, w2, w4, w7, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v0b (m) = yv1 at *
    try generalize P.pow v1b (p) = yv2 at *
    try generalize P.pow u0b (p) = yv3 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q3.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  have hk2 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "a" ∨ ¬∃ j : ℤ, env "m" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h) id
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + c * x ^ 2) p := by grind
  have hU : (PowerExtension.realWithHeads E).powDefined (d + e * x) m := by grind
  have k1 : a + c * x ^ 2 = d * ((1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have k2 : d + e * x = d * (1 + e * x * d⁻¹) := by
    field_simp
  have k3 : (1 + e * x * d⁻¹) + d * a⁻¹ * (a * d⁻¹ + c * x * e⁻¹) = 2 := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hn := powDefined_of_mul_of_int_or_pos_real (E := E) (p := m) hU q2 k2
  have hz : ∀ j : ℤ, p = j → (PowerExtension.realWithHeads E).powDefined (1 + e * x * d⁻¹) p ∧
      (PowerExtension.realWithHeads E).powDefined (a * d⁻¹ + c * x * e⁻¹) p := fun j hj => by
    have h0 := right_ne_zero_of_mul (k1 ▸ (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hQ)
    exact ⟨.inr ⟨left_ne_zero_of_mul h0, j, hj⟩, .inr ⟨right_ne_zero_of_mul h0, j, hj⟩⟩
  have hDV : (PowerExtension.realWithHeads E).powDefined (1 + e * x * d⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined
      (a * d⁻¹ + c * x * e⁻¹) p := by
    rcases hQ with h | ⟨-, j, hj⟩
    · rcases hk1 with ⟨j, hj⟩ | c0
      · exact hz j hj
      · rcases mul_pos_iff.1 ((mul_pos_iff_of_pos_left c0).1 (k1 ▸ h)) with ⟨u, v⟩ | ⟨u, v⟩
        · exact ⟨.inl u, .inl v⟩
        · rcases hk2 with ⟨j, hj⟩ | a0 | h2
          · exact hz j hj
          · have := mul_neg_of_pos_of_neg (mul_pos c0 (inv_pos.2 a0)) v
            linarith
          · rcases hU with h3 | ⟨-, h3⟩
            · have := mul_neg_of_pos_of_neg c0 u
              linarith
            · exact absurd h3 h2
    · exact hz j hj
  exact ⟨hn, hDV.1, hDV.2⟩

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c") * ((env "e"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]))

end OSR.Rubi
