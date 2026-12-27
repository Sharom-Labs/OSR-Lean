module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.0.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_00_02Rule027SqrtTanOverSecRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_02Rule027SqrtTanOverSecRewriting.conditions rubi04_01_00_02Rule027SqrtTanOverSecRewriting.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1)))), ((.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule027SqrtTanOverSecRewriting.conditions F' rubi04_01_00_02Rule027SqrtTanOverSecRewriting.result rubi04_01_00_02Rule027SqrtTanOverSecRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_00_02Rule027SqrtTanOverSecRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "e" = e, env "f" = f at *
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
  have i := inv_mul_cancel₀ s1
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [L.fn.sec_eq, inv_inv]
  linear_combination I.root (b * (I.tan (e + f * x))) 2 * rc + I.root (I.cos (e + f * x)) 2 ^ 2 *
      I.root (b * (I.tan (e + f * x))) 2 * i

theorem rubi04_01_00_02Rule027SqrtTanOverSecRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_02Rule027SqrtTanOverSecRewriting.conditions rubi04_01_00_02Rule027SqrtTanOverSecRewriting.body rubi04_01_00_02Rule027SqrtTanOverSecRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_00_02Rule027SqrtTanOverSecRewriting] at hc'
  simp only [rubi04_01_00_02Rule027SqrtTanOverSecRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_02Rule027SqrtTanOverSecRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_00_02Rule027SqrtTanOverSecRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_02Rule027SqrtTanOverSecRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_00_02Rule027SqrtTanOverSecRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_00_02Rule027SqrtTanOverSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule027SqrtTanOverSecRewriting.heads rubi04_01_00_02Rule027SqrtTanOverSecRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule027SqrtTanOverSecRewriting.heads]) rubi04_01_00_02Rule027SqrtTanOverSecRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_02Rule027SqrtTanOverSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_02Rule027SqrtTanOverSecRewriting]))

theorem rubi04_01_00_02Rule026SecOverSqrtTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_02Rule026SecOverSqrtTanRewriting.conditions rubi04_01_00_02Rule026SecOverSqrtTanRewriting.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1)))), ((.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule026SecOverSqrtTanRewriting.conditions F' rubi04_01_00_02Rule026SecOverSqrtTanRewriting.result
      rubi04_01_00_02Rule026SecOverSqrtTanRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_00_02Rule026SecOverSqrtTanRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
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
  have h3 := hF.2.2
  refine ⟨by grind, by grind, by linear_combination -l, ?_⟩
  rw [L.fn.sec_eq]
  field_simp
  linear_combination -rc

theorem rubi04_01_00_02Rule026SecOverSqrtTanRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi04_01_00_02Rule026SecOverSqrtTanRewriting.conditions rubi04_01_00_02Rule026SecOverSqrtTanRewriting.body rubi04_01_00_02Rule026SecOverSqrtTanRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_00_02Rule026SecOverSqrtTanRewriting] at hc'
  simp only [rubi04_01_00_02Rule026SecOverSqrtTanRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_02Rule026SecOverSqrtTanRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_00_02Rule026SecOverSqrtTanRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_02Rule026SecOverSqrtTanRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_00_02Rule026SecOverSqrtTanRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_00_02Rule026SecOverSqrtTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule026SecOverSqrtTanRewriting.heads rubi04_01_00_02Rule026SecOverSqrtTanRewriting
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule026SecOverSqrtTanRewriting.heads]) rubi04_01_00_02Rule026SecOverSqrtTanRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi04_01_00_02Rule026SecOverSqrtTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi04_01_00_02Rule026SecOverSqrtTanRewriting]))

theorem rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.conditions rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.body F'
      [((.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x"))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.conditions F' rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.result rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨j, hj⟩, q1, q2, q3⟩ := hc
  obtain ⟨⟨d1, h1⟩, d2, h2⟩ := hF
  have c0 := L.fn.sec_ne _ d1
  have s0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hz)
  have T0 : (I.tan (e + f * x)) ≠ 0 := by
    rw [L.fn.tan_eq]
    exact mul_ne_zero s0 (inv_ne_zero c0)
  have dt := L.fn.tan_of _ c0
  have DT := FunctionHasDerivativeAt.tan L.fn dt rfl
  have DS := FunctionHasDerivativeAt.sec L.fn d1 rfl
  have n0 : (I.fn .sec (e + f * x)) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero c0
  obtain ⟨h3, e3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 0 j n h1 h1 (by push_cast; linear_combination hj)
  have u1 := L.alg.ne_zero _ _ h3
  have u2 := L.alg.ne_zero _ _ h1
  have u3 := L.alg.ne_zero _ _ hz
  have a1 := L.pow.int_defined a j q2
  have a2 := L.pow.int_defined _ j c0
  rw [← hj] at a1 a2
  have a3 := L.alg.ne_zero _ _ a2
  have e4 : P.pow (a * (I.fn .sec (e + f * x))) n * P.pow (a * (I.fn .sec (e + f * x))) m = P.pow a
      (m + n) * (P.pow (I.cos (e + f * x)) (m + n))⁻¹ := by
    have e5 : (a * (I.fn .sec (e + f * x))) ^ j = a ^ j * ((I.cos (e + f * x)) ^ j)⁻¹ := by
      rw [L.fn.sec_eq, mul_zpow, inv_zpow]
    rw [e3, hj, L.pow.pow_int, L.pow.pow_int, e5]
    simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
    field_simp
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [L.fn.tan_eq, L.fn.sec_eq]
    field_simp
    ring
  · field_simp
    field_simp at e4
    linear_combination -P.pow (b * (I.tan (e + f * x))) n * e4

theorem rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.conditions rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.body rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting] at hc'
  simp only [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "b")) (by grind)).const_add (0)).congr fun v => by
      slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.heads rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.heads]) rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting]))

end OSR.Rubi
