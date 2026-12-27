module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.2.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add
        (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))) (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions F' rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.result rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hz1, hz2⟩ := hz
  have x0 := L.pow.ne_zero _ _ hF.1
  have x3 := (L.powDefined_sub_ofNat_iff (p := m) 3).2 hF.1
  have x4 : P.pow x (m + -1 * 3) = P.pow x m / x ^ 3 := by
    have := L.pow_sub_ofNat (p := m) x0 3
    rw [show m + -1 * 3 = m + -3 by ring, div_eq_mul_inv]
    exact this
  obtain ⟨-, hF⟩ := hF
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne_zero this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  obtain ⟨n1, l1⟩ := logDeriv_add_div_sq x0 u0
  obtain ⟨n2, l2⟩ := logDeriv_inverse_even_quartic x0 v0
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 + 2⁻¹ * l2
  · rw [x4]
    generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads], fun E _ => rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  have x0 := L.pow.ne_zero _ _ hx.1
  replace hx := hx.2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + b * x ^ 2 + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ := by
    rw [show c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ = (a + b * x ^ 2 + c * x ^ 4) * (x ^ 4)⁻¹ by
      field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl u2, .inl v2⟩

theorem rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc'
  simp only [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      simp_all)
  · exact ⟨((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      simp_all), (hasNonzeroDerivativeNear_quadratic_in_inv_sq (a := env "a") (b := env "b") (env "c") t0
      (by simp_all)).congr fun v => by
      slope_values [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads]) rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]))

theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.result rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hz1, hz2⟩ := hz
  have x0 := L.pow.ne_zero _ _ hF.1
  have x3 := (L.powDefined_sub_ofNat_iff (p := m) 3).2 hF.1
  have x4 : P.pow x (m + -1 * 3) = P.pow x m / x ^ 3 := by
    have := L.pow_sub_ofNat (p := m) x0 3
    rw [show m + -1 * 3 = m + -3 by ring, div_eq_mul_inv]
    exact this
  obtain ⟨-, hF⟩ := hF
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne_zero this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  obtain ⟨n1, l1⟩ := logDeriv_add_div_sq x0 u0
  obtain ⟨n2, l2⟩ := logDeriv_inverse_even_quartic (a := a) (b := 0) (c := c) x0 (by simpa using v0)
  simp only [zero_mul, add_zero, zero_add] at n2 l2
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 + 2⁻¹ * l2
  · rw [x4]
    generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads], fun E _ => rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  have x0 := L.pow.ne_zero _ _ hx.1
  replace hx := hx.2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + a * (x ^ 4)⁻¹ := by
    rw [show c + a * (x ^ 4)⁻¹ = (a + c * x ^ 4) * (x ^ 4)⁻¹ by field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl u2, .inl v2⟩

theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting]
      simp_all)
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting]
      simp_all)

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting]))

theorem rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "p" = p, env "q" = q at *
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
  have e0 : (c) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (c * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at hz0 hz1 ⊢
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
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (1) *
      (((d + (e * (x) ^ 2))) * (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * (x) ^ 2)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (v' := (e * (2 * x ^ 1 * 1))) (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions F' rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 4)) p := by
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
  have e0 : (a + (c * (x) ^ 4)) = (1) * (((d + (e * (x) ^ 2))) *
      (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * (x) ^ 2)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * (4 * x ^ 3 * 1))) (v' := (e * (2 * x ^ 1 * 1)))
      (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads]) rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]))

theorem rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .mul (.var "f") (.var "x")), (.app2 .mul (.int 2) (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have e0 : (e * (x) ^ 2) = (e) * x ^ 2 := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * (x) ^ 2)) (q) (P.pow ((e * (x) ^ 2)) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d1 := u00.1
  obtain ⟨d2, w2⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact u0n (by simp)
  have e1 : (f * x) = (f) * x := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((f * x)) (m) (P.pow ((f * x)) (m)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have u11 : PowerEquals P ((f * x)) ((2 * q)) (P.pow ((f * x)) ((2 * q))) := ⟨by grind, rfl⟩
  have nu11 := u11.ne_zero L
  have d3 := u10.1
  obtain ⟨d4, w4⟩ := (((PowerEquals.int L u1n j1).zpow L (-2)).add L u11).congr
      (b := (2 * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (u10.add L u11).congr (b := (m + (2 * q))) (by push_cast; ring)
  have k_f : f ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c51 := L.pow.int_defined (e) j1 (by simp_all)
  have c3p : P.pow (f) ((2 * ((j1 : ℤ) : 𝕜))) = ((f) ^ j1) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, ← L.pow.pow_int]; push_cast; ring_nf
  have c3pd := L.pow.int_defined (f) ((2) * j1) (by simp_all)
  push_cast at c3pd
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w2 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (f * x) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z11 := congrArg (· ^ j1) f1
    simp only [mul_zpow] at z11
    simp only [← hu1] at nu10 nu11 u1n w4 w5 ⊢
    try simp only [w2, w4, w5, c3p, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z11, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow u0b (q) = yv0 at *
    try generalize P.pow u1b (m) = yv1 at *
    try generalize P.pow u1b ((2 * q)) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "f")) (by
      have h := hF.self_of_nhds
      slope_values [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting] at h
      exact left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _
        (show (PowerExtension.complexWithHeads E).powDefined ((env "f") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.body F'
      [((.app2 .mul (.var "f") (.var "x")), (.app2 .mul (.int 2) (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.conditions F' rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.result rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have e0 : (e * (x) ^ 2) = (e) * x ^ 2 := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * (x) ^ 2)) (q) (P.pow ((e * (x) ^ 2)) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d1 := u00.1
  obtain ⟨d2, w2⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact u0n (by simp)
  have e1 : (f * x) = (f) * x := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((f * x)) (m) (P.pow ((f * x)) (m)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have u11 : PowerEquals P ((f * x)) ((2 * q)) (P.pow ((f * x)) ((2 * q))) := ⟨by grind, rfl⟩
  have nu11 := u11.ne_zero L
  have d3 := u10.1
  obtain ⟨d4, w4⟩ := (((PowerEquals.int L u1n j1).zpow L (-2)).add L u11).congr
      (b := (2 * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (u10.add L u11).congr (b := (m + (2 * q))) (by push_cast; ring)
  have k_f : f ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c51 := L.pow.int_defined (e) j1 (by simp_all)
  have c3p : P.pow (f) ((2 * ((j1 : ℤ) : 𝕜))) = ((f) ^ j1) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, ← L.pow.pow_int]; push_cast; ring_nf
  have c3pd := L.pow.int_defined (f) ((2) * j1) (by simp_all)
  push_cast at c3pd
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w2 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (f * x) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z11 := congrArg (· ^ j1) f1
    simp only [mul_zpow] at z11
    simp only [← hu1] at nu10 nu11 u1n w4 w5 ⊢
    try simp only [w2, w4, w5, c3p, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z11, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow u0b (q) = yv0 at *
    try generalize P.pow u1b (m) = yv1 at *
    try generalize P.pow u1b ((2 * q)) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.body rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "f")) (by
      have h := hF.self_of_nhds
      slope_values [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting] at h
      exact left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _
        (show (PowerExtension.complexWithHeads E).powDefined ((env "f") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.heads]) rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting]))

theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.int 4)))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions F' rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (d + e * x ^ 2) q := by grind
  have hg : P.powDefined (f * x) m := by grind
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have ew : d * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ + -1 * e * x ^ 2 * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ =
      (d + e * x ^ 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * q = -q by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_excluded_points_are_simple_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SimpleZeros I P rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.excluded := by
  intro env hc t hF e he
  slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc
  simp only [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, List.mem_singleton] at he
  obtain rfl := he
  refine ⟨fun v => env "d" ^ 2 + -1 * env "e" ^ 2 * v ^ 4, _, .of_forall fun v => ⟨?_, ?_⟩,
    ((hasDerivAt_pow 4 t).const_mul _).const_add _, fun h0 h1 => ?_⟩
  · slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]
  · slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]
  · have d0 : env "d" ≠ 0 := by grind
    have e0 : env "e" ≠ 0 := by grind
    have t0 : t = 0 := by simpa [e0] using h1
    simp [t0, d0] at h0

theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads], fun E _ =>
      ⟨(rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_excluded_points_are_simple_zeros (InterpretationLaws.realWithHeads E)).excluded_point_isolated (InterpretationLaws.realWithHeads E),
    rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.pow (.var "d") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 4))))]
      _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "f" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact q1.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at h
      exact h)
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hp
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hg : (PowerExtension.realWithHeads E).powDefined (f * x) m := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  exact powDefined_of_mul_of_int_or_pos_real hg x0 rfl

theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_cuts_and_zeros ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads]) rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex 
    (fun E => rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]))

end OSR.Rubi
