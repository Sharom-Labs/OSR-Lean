module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRule007
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.body rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.result rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨rfl, hc⟩ := hc
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have hx0 := L.pow.ne_zero _ _ hx
  have hx4 := L.pow_sub_one (p := n) hx0
  have hx5 := L.pow_sub_one (p := 2 * n) hx0
  have e : c * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      (((b * (2)⁻¹) + (c * P.pow (x) (n)))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) (by
    obtain ⟨_, ⟨n, h⟩, hr⟩ := hc
    exact ⟨2 * n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.heads rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.heads rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting.conditions rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting.body rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting.result
      rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨n, h⟩ := hc.2.1
  have e : 4 * c * (a + b * x ^ 2 + c * x ^ 4) = (b + 2 * c * x ^ 2) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ hF
  have w0 : b + 2 * c * x ^ 2 ≠ 0 := by grind
  have d : P.powDefined (b + 2 * c * x ^ 2) (2 * p) := by
    rw [show 2 * p = ((2 * n + 1 : ℤ) : 𝕜) by push_cast; grind]
    exact L.pow.int_defined _ _ w0
  have h1 := L.alg.ne_zero _ _ d
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting_holds_real : rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.real)

theorem rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting_holds_complex : rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complex)

theorem rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n"))) (.pow (.var "b") (.int (-1))))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.conditions F' rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.result rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = (a) *
      ((1 + (((2 * c) * P.pow (x) (n)) * (b)⁻¹))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_scaled_pow_div_square_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logDeriv_of_eq_const_mul_sq (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := (((2 * c) * (n * P.pow x (n + -1))) *
      (b)⁻¹)) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (I.ext.fn "u" [x]) * h5

theorem rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.body rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (2 * (env "c")) * ((env "b"))⁻¹) (by grind)).const_add (1)).congr fun
        v => by
      slope_values [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting]
      ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.heads rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.heads]) rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting]))

theorem rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.conditions rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.int 2))) (.pow (.var "b") (.int (-1))))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.result rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by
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
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (a) * ((1 + (((2 * c) * (x) ^ 2) * (b)⁻¹))) ^ 2
      := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_scaled_pow_div_square_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logDeriv_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (((2 * c) * (2 * x ^ 1 * 1)) * (b)⁻¹)) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination 1 * h5

theorem rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.conditions rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.body rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (2 * (env "c")) * ((env "b"))⁻¹) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting]
      ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.heads rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.heads]) rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.result rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain ⟨hz0, hz1⟩ := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * P.pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : (a + (c * P.pow (x) ((2 * n)))) = (1) * (((d + (e * P.pow (x) (n)))) *
      (((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * P.pow (x) (n))) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * ((2 * n) * P.pow x ((2 * n) + -1))))
      (v' := (e * (n * P.pow x (n + -1)))) (w' := ((c * (n * P.pow x (n + -1))) * (e)⁻¹)) u0 v0 w0
      e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (I.ext.fn "u" [x]) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) * h5

theorem rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.body rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.heads rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.heads]) rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting]))

theorem rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain ⟨hz0, hz1⟩ := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * P.pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = (1) *
      (((d + (e * P.pow (x) (n)))) * (((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * P.pow (x) (n))) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (v' := (e * (n * P.pow x (n + -1))))
      (w' := ((c * (n * P.pow x (n + -1))) * (e)⁻¹)) u0 v0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (I.ext.fn "u" [x]) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) * h5

theorem rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p, env "q" = q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : (e ^ 2 * c⁻¹) * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      ((d + (e * P.pow (x) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p *
      (P.pow ((d + (e * P.pow (x) (n)))) (2 * p))⁻¹ * P.pow ((d + (e * P.pow (x) (n)))) (2 * p) =
      P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := (e * (n * P.pow x (n + -1)))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (q) ((2 * p)) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · rw [g0']; linear_combination (u) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) * h5

theorem rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.result rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2 * (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ *
      (I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2)⁻¹ = (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (c * (4 * x ^ 3 * 1))) (v' := ((c * (4 * x ^ 3 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination ((d + (e * (x) ^ 2))) * h5

theorem rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads], fun E _ => rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q2
      slope_values [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.body rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_fourth_power t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting]))

theorem rubi01_02_02_01Rule027QuarticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Rule027QuarticPowerRewriting.conditions rubi01_02_02_01Rule027QuarticPowerRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule027QuarticPowerRewriting.conditions F' rubi01_02_02_01Rule027QuarticPowerRewriting.result rubi01_02_02_01Rule027QuarticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_01Rule027QuarticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  have q1 := hc
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)
      (P.pow (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) * (((b * (x) ^ 2) + (c * (x) ^ 4)))⁻¹
      = (2) * x⁻¹ + ((c * (2 * x ^ 1 * 1))) * ((b + (c * (x) ^ 2)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0
      (by
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_01Rule027QuarticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_01Rule027QuarticPowerRewriting.conditions rubi01_02_02_01Rule027QuarticPowerRewriting.body rubi01_02_02_01Rule027QuarticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_01Rule027QuarticPowerRewriting] at hc'
  simp only [rubi01_02_02_01Rule027QuarticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule027QuarticPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_02_01Rule027QuarticPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule027QuarticPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_02_01Rule027QuarticPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_01Rule027QuarticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule027QuarticPowerRewriting.heads rubi01_02_02_01Rule027QuarticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule027QuarticPowerRewriting.heads]) rubi01_02_02_01Rule027QuarticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_01Rule027QuarticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_01Rule027QuarticPowerRewriting]))

theorem rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.result rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨hD, hx, hQ⟩ := hF
  obtain ⟨dx, hD⟩ := hD
  obtain rfl : p = -q := by linear_combination q3
  obtain ⟨c0, k0⟩ := q6
  have hX := (L.alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hX
  have sc : a + c * P.pow x (2 * n) =
      (-1 * e ^ 2 * c⁻¹)⁻¹ * ((d + e * P.pow x n) * (d + -1 * e * P.pow x n)) := by
    rw [hX]
    field_simp
    first
      | linear_combination q2
      | linear_combination -q2
  have hk : (∃ j : ℤ, q = j) ∨ I.lt 0 (-1 * e ^ 2 * c⁻¹) := q5.imp id And.right
  have hK : P.powDefined (-1 * e ^ 2 * c⁻¹) q := by
    rcases hk with ⟨j, rfl⟩ | h
    · exact L.pow.int_defined _ j k0
    · exact J.pos _ _ h
  have hD2 := L.pow_neg_defined hD
  obtain ⟨-, sg⟩ := L.take_conjugates J (z := e * P.pow x n)
    (q4.imp (fun ⟨j, hj⟩ => ⟨-j, by rw [hj]; push_cast; rfl⟩) id) rfl (by ring) (by
      rcases hk with ⟨j, hj⟩ | h
      · exact .inl ⟨-j, by rw [hj]; push_cast; rfl⟩
      · exact .inr (J.pos_inv _ h)) sc hQ hD2 hz
  try rw [show (-1 : 𝕜) * q = -q by ring]
  refine ⟨⟨dx, hz⟩, by grind, ?_⟩
  rw [sg, (J.inv _ _ hK).2, L.pow_neg hD]
  have n1 := L.pow_ne hD
  field_simp

theorem rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.heads rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.heads], fun E _ => rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨⟨dx, hD⟩, -, hQ⟩ := hx
  obtain rfl : p = -q := by linear_combination q3
  obtain ⟨c0, k0⟩ := q6
  have hX := ((InterpretationLaws.realWithHeads E).alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : ℝ) = 2 * n by push_cast; ring] at hX
  have sc : (-1 * e ^ 2 * c⁻¹) * (a + c * (PowerExtension.realWithHeads E).pow x (2 * n)) =
      (d + e * (PowerExtension.realWithHeads E).pow x n) * (d + -1 * e * (PowerExtension.realWithHeads E).pow x n) := by
    rw [hX]
    field_simp
    first
      | linear_combination q2
      | linear_combination -q2
  have hz : ∀ j : ℤ, q = j → (PowerExtension.realWithHeads E).powDefined
      (d + -1 * e * (PowerExtension.realWithHeads E).pow x n) (-q) := fun j hj =>
    .inr ⟨right_ne_zero_of_mul (sc ▸ mul_ne_zero k0 ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hQ)), -j, by
      rw [hj]; push_cast; rfl⟩
  rcases hD with h1 | ⟨-, j, hj⟩
  · rcases hQ with h2 | ⟨-, j, hj⟩
    · rcases q5 with ⟨j, hj⟩ | h3
      · exact hz j hj
      · have h4 := mul_pos (show 0 < -1 * e ^ 2 * c⁻¹ from h3.2) h2
        rw [sc] at h4
        exact .inl ((mul_pos_iff_of_pos_left h1).1 h4)
    · exact hz (-j) (by push_cast; linear_combination -hj)
  · exact hz j hj

theorem rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.body rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := ((-1) * (env "e"))) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.heads rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.heads]) rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting]))

theorem rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.heads rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts

end OSR.Rubi
