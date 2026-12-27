module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body F'
      [((.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions F' rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨j, rfl⟩, q1, q2⟩ := hc
  obtain ⟨⟨h1, h2⟩, d1, h3⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have n0 := L.pow.ne_zero _ _ hz
  have a0 := L.pow.ne_zero _ _ h2
  have D := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have e1 : a + b * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (b + a * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have b0 : b + a * (I.fn .csc (e + f * x)) ≠ 0 := fun h => a0 (by rw [e1, h, mul_zero])
  have b1 := L.pow.int_defined _ j b0
  have h4 := L.pow.defined_of_eq_add_int j hz (add_comm (j : 𝕜) p)
  have h5 := L.pow.pow_eq_pow_mul_zpow j n0 (add_comm (j : 𝕜) p)
  have u4 := L.alg.ne_zero _ _ h4
  have u5 := L.alg.ne_zero _ _ hz
  have s1 := zpow_ne_zero j s0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    ring
  · rw [h5, L.pow.pow_int, L.pow.pow_int, e1, mul_zpow]
    have e2 : (I.fn .csc (e + f * x)) ^ j = ((I.sin (e + f * x)) ^ j)⁻¹ := by rw
      [L.fn.csc_eq, inv_zpow]
    rw [e2]
    field_simp

theorem rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc'
  simp only [rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv
      grind)).const_add (0)).congr fun v => by
      slope_values [rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.heads rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.heads]) rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting]))

theorem rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions F' rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨j, rfl⟩, q1, q2⟩ := hc
  obtain ⟨⟨⟨d1, h1⟩, h2⟩, d2, h3⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have n0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have a0 := L.pow.ne_zero _ _ h3
  have D := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have e1 : d + c * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (c + d * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have b0 : d + c * (I.sin (e + f * x)) ≠ 0 := e1 ▸ mul_ne_zero s0 a0
  have b1 := L.pow.int_defined _ j b0
  have h4 := L.pow.defined_of_eq_add_int j hz (add_comm (j : 𝕜) p)
  have h5 := L.pow.pow_eq_pow_mul_zpow j s0 (add_comm (j : 𝕜) p)
  have u4 := L.alg.ne_zero _ _ h4
  have u5 := L.alg.ne_zero _ _ hz
  have s1 := zpow_ne_zero j s0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    ring
  · rw [h5, L.pow.pow_int, L.pow.pow_int, e1, mul_zpow]
    field_simp

theorem rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc'
  simp only [rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.heads rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.heads]) rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting]))

theorem rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body F'
      [((.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x"))))), (.var "m")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .csc
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions F' rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨⟨⟨d1, h1⟩, h2⟩, d2, h3⟩ := hF
  have s0 := L.fn.csc_ne _ d1
  have n0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have a0 := L.pow.ne_zero _ _ h2
  have b0 := L.pow.ne_zero _ _ z2
  have D := FunctionHasDerivativeAt.csc L.fn d1 rfl
  obtain ⟨h4, e4⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (p + -1 * m) h1 z1 (by push_cast; ring)
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have l := logarithmic_derivative_mul_sub_eq_zero m a0 n0 (z := b + a * (I.fn .csc (e + f * x))) (by
      rw [L.fn.csc_eq]
      field_simp
      ring)
    (u' := b * ((I.cos (e + f * x)) * f)) (v' := -((I.fn .csc (e + f * x)) *
      (I.fn .cot (e + f * x))) * f) (z' := a * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [e4]
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one]
  field_simp

theorem rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc'
  simp only [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv
      grind)).const_mul (c := (env "g")) (by grind)).const_add (0)).congr fun v => by
      slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv
      grind)).const_mul (c := (env "a")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.heads rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.heads]) rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting]))

end OSR.Rubi
