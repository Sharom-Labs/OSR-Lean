module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.Toolkit.HalfAngles
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-!
# Rubi section 1.2.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add
        (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))) (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1)))), ((.var "x"), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions F' rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.result rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hz1, hz2, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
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
  · generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads], fun E _ =>
      ⟨excludedPointsAreIsolated_var, rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [exprValue] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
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
  exact ⟨.inl u2, .inl v2, .inr ⟨x0, 0, by simp⟩⟩

theorem rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc'
  simp only [rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      simp_all)
  · exact ⟨((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      simp_all), (hasNonzeroDerivativeNear_quadratic_in_inv_sq (a := env "a") (b := env "b") (env "c") t0
      (by simp_all)).congr fun v => by
      slope_values [rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads]) rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (.inr rfl)
    fun E => rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule104OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]))

theorem rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1)))), ((.var "x"), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.result rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hz1, hz2, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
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
  · generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads], fun E _ =>
      ⟨excludedPointsAreIsolated_var, rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [exprValue] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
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
  exact ⟨.inl u2, .inl v2, .inr ⟨x0, 0, by simp⟩⟩

theorem rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting]
      simp_all)
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting]
      simp_all)

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (.inr rfl)
    fun E => rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting]))

theorem rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (N : InterpretationLawsNearPoint I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b")
        (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.app2 .mul (.var "a")
        (.pow (.pow (.var "x") (.int 4)) (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.var "x"), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.conditions F' rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.result rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  have hu : env "a" + env "b" * x ^ 2 + env "c" * x ^ 4 ≠ 0 ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun x0 => N.radicand
      (fun y => env "a" + env "b" * y ^ 2 + env "c" * y ^ 4)
      (env "b" * (2 * x) + env "c" * (4 * x ^ 3)) x ?_
      (hN.mono fun v hv => by slope_values [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hv; exact hv.1) fun h0 h1 => hc.1 ?_
    · exact ((((hasStrictDerivAt_id x).pow 2).const_mul (env "b")).const_add (env "a")).add
        (((hasStrictDerivAt_id x).pow 4).const_mul (env "c")) |>.congr_deriv (by simp)
    · have h2 : env "b" + 2 * env "c" * x ^ 2 = 0 :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero x0) (by linear_combination h1)
      linear_combination (env "b" + 2 * env "c" * x ^ 2) * h2 - 4 * env "c" * h0
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hz2, hz1, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
  have v0 := hu.resolve_right x0
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne_zero this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨h2, h1, h3⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero h1 h3
  have v1 := L.root_ne_zero h2 v0
  obtain ⟨n1, l1⟩ := logDeriv_add_div_sq x0 u0
  obtain ⟨n2, l2⟩ := logDeriv_inverse_even_quartic x0 v0
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 - 2⁻¹ * l2
  · generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads], fun E _ =>
      ⟨excludedPointsAreIsolated_var, rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [exprValue] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have N := InterpretationLawsNearPoint.realWithHeads E
  have hu : env "a" + env "b" * x ^ 2 + env "c" * x ^ 4 ≠ 0 ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun x0 => N.radicand
      (fun y => env "a" + env "b" * y ^ 2 + env "c" * y ^ 4)
      (env "b" * (2 * x) + env "c" * (4 * x ^ 3)) x ?_
      (hF.mono fun v hv => by slope_values [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hv; exact hv.1) fun h0 h1 => hc.1 ?_
    · exact ((((hasStrictDerivAt_id x).pow 2).const_mul (env "b")).const_add (env "a")).add
        (((hasStrictDerivAt_id x).pow 4).const_mul (env "c")) |>.congr_deriv (by simp)
    · have h2 : env "b" + 2 * env "c" * x ^ 2 = 0 :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero x0) (by linear_combination h1)
      linear_combination (env "b" + 2 * env "c" * x ^ 2) * h2 - 4 * env "c" * h0
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨h2, h1, h3⟩ := hx
  have u0 := L.ne_zero_of_root_ne_zero h1 h3
  have v0 := hu.resolve_right x0
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + b * x ^ 2 + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ := by
    rw [show c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ = (a + b * x ^ 2 + c * x ^ 4) * (x ^ 4)⁻¹ by
      field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl v2, .inl u2, .inr ⟨x0, 0, by simp⟩⟩

theorem rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.body rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]
      simp_all), (hasNonzeroDerivativeNear_quadratic_in_inv_sq (a := env "a") (b := env "b") (env "c") t0
      (by simp_all)).congr fun v => by
      slope_values [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]⟩
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]
      simp_all)

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads]) rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inr rfl)
    fun E => rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]))

theorem rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (N : InterpretationLawsNearPoint I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.var "c") (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "e")
        (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))),
        (.pow (.int 2) (.int (-1)))), ((.var "x"), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.conditions F' rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.result rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  have hu : env "a" + env "c" * x ^ 4 ≠ 0 ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun x0 => N.radicand
      (fun y => env "a" + env "c" * y ^ 4)
      (env "c" * (4 * x ^ 3)) x ?_
      (hN.mono fun v hv => by slope_values [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting] at hv; exact hv.1) fun _ => ?_
    · simpa using ((hasStrictDerivAt_pow 4 x).const_mul (env "c")).const_add (env "a")
    · exact mul_ne_zero hc.2.1 (mul_ne_zero (by norm_num) (pow_ne_zero 3 x0))
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hz2, hz1, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
  have v0 := hu.resolve_right x0
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne_zero this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨h2, h1, h3⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero h1 h3
  have v1 := L.root_ne_zero h2 v0
  obtain ⟨n1, l1⟩ := logDeriv_add_div_sq x0 u0
  obtain ⟨n2, l2⟩ := logDeriv_inverse_even_quartic (a := a) (b := 0) (c := c) x0 (by simpa using v0)
  simp only [zero_mul, add_zero, zero_add] at n2 l2
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 - 2⁻¹ * l2
  · generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.heads], fun E _ =>
      ⟨excludedPointsAreIsolated_var, rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [exprValue] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting] at hc hx ⊢
  have N := InterpretationLawsNearPoint.realWithHeads E
  have hu : env "a" + env "c" * x ^ 4 ≠ 0 ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun x0 => N.radicand
      (fun y => env "a" + env "c" * y ^ 4)
      (env "c" * (4 * x ^ 3)) x ?_
      (hF.mono fun v hv => by slope_values [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting] at hv; exact hv.1) fun _ => ?_
    · simpa using ((hasStrictDerivAt_pow 4 x).const_mul (env "c")).const_add (env "a")
    · exact mul_ne_zero hc.2.1 (mul_ne_zero (by norm_num) (pow_ne_zero 3 x0))
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨h2, h1, h3⟩ := hx
  have u0 := L.ne_zero_of_root_ne_zero h1 h3
  have v0 := hu.resolve_right x0
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + a * (x ^ 4)⁻¹ := by
    rw [show c + a * (x ^ 4)⁻¹ = (a + c * x ^ 4) * (x ^ 4)⁻¹ by field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl v2, .inl u2, .inr ⟨x0, 0, by simp⟩⟩

theorem rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.body rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting]
      simp_all)
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting]
      simp_all)

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.heads]) rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inr rfl)
    fun E => rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting]))

theorem rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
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
  · linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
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
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions F' rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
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
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads]) rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]))

theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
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
  have e0 : (e ^ 2 * c⁻¹) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((d + (e * (x) ^ 2))) ^ 2 := by
      grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) p *
      (P.pow ((d + (e * (x) ^ 2))) (2 * p))⁻¹ * P.pow ((d + (e * (x) ^ 2))) (2 * p) = P.pow
      (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (e * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) ((2 * p)) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.result rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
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
  · first
      | linear_combination (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5)

theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads], fun E _ => rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_fourth_power t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting]))

theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.result rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc hF hz ⊢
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

theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads], fun E _ => rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q2
      slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.body rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_fourth_power t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_03Version4_16Rule027QuadraticBinomialOverSqrtQuarticBinomialRewriting]))

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions F' rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.result rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerEquals.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d2 := a0.1
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d3, w3⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d4 := v00.1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by
    try simp only [w1]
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
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) * (((b * (x) ^ 2) + (c * (x) ^ 4)))⁻¹
      = (2) * x⁻¹ + ((c * (2 * x ^ 1 * 1))) * ((b + (c * (x) ^ 2)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0
      (by
    try simp only [w1]
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    try simp only [w1, w3, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.body rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hc'
  simp only [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.heads rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.heads]) rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting]))

theorem rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.var "a") (.int (-1)))) (.pow (.var "x") (.int 2))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1))))
        (.pow (.var "x") (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions F' rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.result rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have e1 : 1 + e * d⁻¹ * x ^ 2 = (d + e * x ^ 2) * d⁻¹ := by
    field_simp
  have e2 : 1 + b * a⁻¹ * x ^ 2 + c * a⁻¹ * x ^ 4 = (a + b * x ^ 2 + c * x ^ 4) * a⁻¹ := by
    field_simp
  rw [e1, e2] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  have r1 := L.root_of_half _ _ 1 h1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 h2 (by norm_num)
  have n1 := L.root_ne_zero r1 (L.pow.ne_zero _ _ h1)
  have n2 := L.root_ne_zero r2 (L.pow.ne_zero _ _ h2)
  have t1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have t2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h2)
  have r3 : I.rootDefined (d + e * x ^ 2) 2 := by grind
  have r4 : I.rootDefined (a + b * x ^ 2 + c * x ^ 4) 2 := by grind
  have n3 := L.root_ne_zero r3 t1
  have n4 := L.root_ne_zero r4 t2
  refine ⟨by grind, by grind, by ring, ?_⟩
  generalize I.root ((d + e * x ^ 2) * d⁻¹) 2 = y1 at *
  generalize I.root ((a + b * x ^ 2 + c * x ^ 4) * a⁻¹) 2 = y2 at *
  generalize I.root (d + e * x ^ 2) 2 = y3 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = y4 at *
  field_simp

theorem rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads], fun E _ => rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc hx ⊢
  have x0 : 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    have h := exprValue_pos_of_ln_defined_real q2
    slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at h
    exact h
  have x1 : 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    have h := exprValue_pos_of_ln_defined_real q3
    slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at h
    exact h
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have r1 : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (d + e * x ^ 2) 2 := by grind
  have r2 : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a + b * x ^ 2 + c * x ^ 4) 2 := by grind
  have t1 : d + e * x ^ 2 ≠ 0 := by
    intro h
    have k := (L.root_sq _ r1).trans h
    exact (show _ ≠ (0 : ℝ) from left_ne_zero_of_mul hx.2) (pow_eq_zero_iff two_ne_zero |>.1 k)
  have t2 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    intro h
    have k := (L.root_sq _ r2).trans h
    exact (show _ ≠ (0 : ℝ) from right_ne_zero_of_mul hx.2) (pow_eq_zero_iff two_ne_zero |>.1 k)
  exact ⟨powDefined_of_mul_of_int_or_pos_real (L.root_pow _ 2⁻¹ r1 t1) (.inr x1) (by field_simp),
    powDefined_of_mul_of_int_or_pos_real (L.root_pow _ 2⁻¹ r2 t2) (.inr x0) (by field_simp)⟩

theorem rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc'
  simp only [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "e") * ((env "d"))⁻¹)) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hv ⊢
      grind,
      ((hasNonzeroDerivativeNear_quadratic (b := (env "b") * (env "a")⁻¹) (c := (env "c") * (env "a")⁻¹) (HasNonzeroDerivativeNear.sq t)
        (.of_forall fun v => ((hasDerivAt_pow 2 v).differentiableAt)) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting.heads]) rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule103OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting]))

theorem rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.var "a") (.int (-1)))) (.pow (.var "x") (.int 2))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1))))
        (.pow (.var "x") (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.conditions F' rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.result rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e1 : 1 + e * d⁻¹ * x ^ 2 = (d + e * x ^ 2) * d⁻¹ := by
    field_simp
  have e2 : 1 + b * a⁻¹ * x ^ 2 + c * a⁻¹ * x ^ 4 = (a + b * x ^ 2 + c * x ^ 4) * a⁻¹ := by
    field_simp
  rw [e1, e2] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  have r1 := L.root_of_half _ _ 1 h1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 h2 (by norm_num)
  have n1 := L.root_ne_zero r1 (L.pow.ne_zero _ _ h1)
  have n2 := L.root_ne_zero r2 (L.pow.ne_zero _ _ h2)
  have t1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have t2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h2)
  have r3 : I.rootDefined (d + e * x ^ 2) 2 := by grind
  have r4 : I.rootDefined (a + b * x ^ 2 + c * x ^ 4) 2 := by grind
  have n3 := L.root_ne_zero r3 t1
  have n4 := L.root_ne_zero r4 t2
  refine ⟨by grind, by grind, by ring, ?_⟩
  generalize I.root ((d + e * x ^ 2) * d⁻¹) 2 = y1 at *
  generalize I.root ((a + b * x ^ 2 + c * x ^ 4) * a⁻¹) 2 = y2 at *
  generalize I.root (d + e * x ^ 2) 2 = y3 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = y4 at *
  field_simp

theorem rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.conditions rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.body rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "e") * ((env "d"))⁻¹)) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting] at hv ⊢
      grind,
      ((hasNonzeroDerivativeNear_quadratic (b := (env "b") * (env "a")⁻¹) (c := (env "c") * (env "a")⁻¹) (HasNonzeroDerivativeNear.sq t)
        (.of_forall fun v => ((hasDerivAt_pow 2 v).differentiableAt)) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads]) rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]))

end OSR.Rubi
