module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.VariableExcludedPoints
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-!
# Rubi section 1.2.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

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
theorem rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads]) rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inr rfl)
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
theorem rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting.heads]) rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inr rfl)
    fun E => rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting]))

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
theorem rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting.heads]) rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting]))

end OSR.Rubi
