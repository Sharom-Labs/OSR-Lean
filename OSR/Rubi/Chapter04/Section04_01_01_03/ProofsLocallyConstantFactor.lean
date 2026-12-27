module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.conditions rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1)))), ((.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.conditions F' rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.result rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  have c0 := L.pow.ne_zero _ _ z1
  have s0 := L.pow.ne_zero _ _ z2
  have dc := L.root_of_half _ _ 1 z1 (by norm_num)
  have ds := L.root_of_half _ _ 1 z2 (by norm_num)
  have rc := L.root_sq _ dc
  have c1 := L.root_ne_zero dc c0
  have s1 := L.root_ne_zero ds s0
  have T0 : (I.tan (e + f * x)) ≠ 0 := by
    rw [L.fn.tan_eq]
    exact mul_ne_zero s0 (inv_ne_zero c0)
  have dt := L.fn.tan_of _ c0
  have DT := FunctionHasDerivativeAt.tan L.fn dt rfl
  have TC : (I.sin (e + f * x)) = (I.cos (e + f * x)) * (I.tan (e + f * x)) := by
    rw [L.fn.tan_eq]
    field_simp
  have l := logarithmic_derivative_mul_sub_eq_zero (2⁻¹ : 𝕜) c0 T0 TC
    (u' := -(I.sin (e + f * x)) * f) (v' := (1 + (I.tan (e + f * x)) ^ 2) * f)
      (z' := (I.cos (e + f * x)) * f)
    (by linear_combination f * (I.tan (e + f * x)) * TC)
  have h3 := hF.2
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  field_simp

theorem rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.conditions rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.body rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting] at hc'
  simp only [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.heads rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting.heads]) rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting]))

theorem rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.conditions rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1)))), ((.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.conditions F' rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.result
      rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "osrIntegral1" =
      osrIntegral1 at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  have c0 := L.pow.ne_zero _ _ z1
  have s0 := L.pow.ne_zero _ _ z2
  have dc := L.root_of_half _ _ 1 z1 (by norm_num)
  have ds := L.root_of_half _ _ 1 z2 (by norm_num)
  have rc := L.root_sq _ dc
  have c1 := L.root_ne_zero dc c0
  have s1 := L.root_ne_zero ds s0
  have T0 : (I.tan (e + f * x)) ≠ 0 := by
    rw [L.fn.tan_eq]
    exact mul_ne_zero s0 (inv_ne_zero c0)
  have dt := L.fn.tan_of _ c0
  have DT := FunctionHasDerivativeAt.tan L.fn dt rfl
  have TC : (I.sin (e + f * x)) = (I.cos (e + f * x)) * (I.tan (e + f * x)) := by
    rw [L.fn.tan_eq]
    field_simp
  have l := logarithmic_derivative_mul_sub_eq_zero (2⁻¹ : 𝕜) c0 T0 TC
    (u' := -(I.sin (e + f * x)) * f) (v' := (1 + (I.tan (e + f * x)) ^ 2) * f)
      (z' := (I.cos (e + f * x)) * f)
    (by linear_combination f * (I.tan (e + f * x)) * TC)
  have h3 := left_ne_zero_of_mul hF.2
  have h4 := right_ne_zero_of_mul hF.2
  refine ⟨by grind, by grind, by linear_combination -l, ?_⟩
  field_simp

theorem rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.conditions rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.body rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting] at hc'
  simp only [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.heads rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting.heads]) rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting]))

end OSR.Rubi
