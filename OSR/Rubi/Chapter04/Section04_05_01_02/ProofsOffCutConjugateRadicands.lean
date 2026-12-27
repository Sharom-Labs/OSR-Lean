module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutConjugateRadicands
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LocallyConstantPairs
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.1.2: powers with the radicands a + b csc(e + f x) and a - b csc(e + f x), off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P) (S : PositivityLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.body F' [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.result rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.integrals rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, ha, ⟨b0, hq⟩, f0⟩ := hc
  obtain ⟨⟨hs, hX⟩, -, hD⟩ := hF
  obtain ⟨z1, z2⟩ := hz
  have a0 : a ≠ 0 := (L.root_of_pos _ ha).2
  have hC := hq
  have hk : I.lt 0 (d * b⁻¹) := by
    have := S.mul _ _ (S.inv _ ha) hC
    rwa [show a⁻¹ * (a * d * b⁻¹) = (d * b⁻¹) by field_simp] at this
  have k0 : (d * b⁻¹) ≠ 0 := (L.root_of_pos _ hk).2
  have d0 : d ≠ 0 := fun h => k0 (by rw [h]; ring)
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FunctionHasDerivativeAt.cot L.fn hct rfl
  have D2 := FunctionHasDerivativeAt.csc L.fn hs rfl
  have q := L.fn.sq (e + f * x)
  have ut : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have u0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have X0 := L.pow.ne_zero _ _ z1
  have Y0 := L.pow.ne_zero _ _ z2
  have rX := L.root_of_half _ _ 1 z1 (by norm_num)
  have rY := L.root_of_half _ _ 1 z2 (by norm_num)
  have RX := L.root_sq _ rX
  have RY := L.root_sq _ rY
  have RX0 := L.root_ne_zero rX X0
  have RY0 := L.root_ne_zero rY Y0
  have F0 := mul_ne_zero (L.alg.ne_zero _ _ hX) (L.alg.ne_zero _ _ hD)
  have m0 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hXY : (a + b * I.fn .csc (e + f * x)) * (a + -1 * b * I.fn .csc (e + f * x)) = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    linear_combination I.fn .csc (e + f * x) ^ 2 * h1 - a ^ 2 * ut
  have t0 : I.fn .cot (e + f * x) ≠ 0 := fun h => mul_ne_zero X0 Y0 (by rw [hXY, h]; ring)
  have sl := logarithmic_derivative_div_two_sqrt_eq_zero (X' := b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (Y' := -1 * b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (t' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) X0 Y0 t0 hXY (by
      linear_combination -2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * h1 + 2 * a ^ 2 * I.fn .cot (e + f * x) * f * ut)
  have eD : d * I.fn .csc (e + f * x) = (d * b⁻¹) * (b * I.fn .csc (e + f * x)) := by field_simp
  rw [eD] at hD F0 ⊢
  obtain ⟨v0, eP⟩ := U.mul_pow_of_int_or_pos L.alg (.inr hk) hD
  have V0 : (b * I.fn .csc (e + f * x)) ≠ 0 := mul_ne_zero b0 u0
  have eA : (a * d * b⁻¹) = a * (d * b⁻¹) := by ring
  have pC := L.powDefined_of_pos (p := n) hC
  have pA := L.powDefined_of_pos (p := n) ha
  have pA2 := L.powDefined_of_pos (p := n + -1 * 2) ha
  have eC : P.pow (a * d * b⁻¹) n = P.pow a n * P.pow (d * b⁻¹) n := by
    rw [eA] at pC ⊢
    exact (U.mul_pow_of_int_or_pos L.alg (.inr ha) pC).2
  have A0 := L.alg.ne_zero _ _ pA
  have eA2 : P.pow a (n + -1 * 2) = P.pow a n * (a ^ 2)⁻¹ := by
    rw [show n + -1 * 2 = n + ((-2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_add_int _ _ _ a0, zpow_neg]
    norm_cast
  obtain ⟨v1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) v0 v0 (by push_cast; ring)
  obtain ⟨p1, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * 2⁻¹) hX z1 (by push_cast; ring)
  have e3 : a + -1 * (a + -1 * b * I.fn .csc (e + f * x)) = (b * I.fn .csc (e + f * x)) := by ring
  have e4 : 2 * a + -1 * (a + -1 * b * I.fn .csc (e + f * x)) = a + b * I.fn .csc (e + f * x) := by ring
  rw [e3, e4]
  refine ⟨⟨hs, D2⟩, ⟨⟨v1, p1⟩, rY, RY0⟩, ⟨⟨⟨m0, ⟨⟨a0, d0⟩, b0⟩, pC⟩, hct, t0, D1⟩, ⟨⟨⟨a0, pA2⟩, f0⟩, ⟨hs, X0, D2⟩, rX⟩, ⟨hs, Y0, D2⟩, rY⟩,
    sl, ?_, .inl F0⟩
  rw [e1, e2, eP, eC, eA2, L.pow_half _ X0]
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one]
  have key : I.root (a + b * I.fn .csc (e + f * x)) 2 ^ 2 * I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 ^ 2 = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    rw [RX, RY, hXY]
  generalize P.pow (a + b * I.fn .csc (e + f * x)) m = M at *
  generalize P.pow (b * I.fn .csc (e + f * x)) n = V at *
  generalize P.pow (d * b⁻¹) n = K at *
  generalize P.pow a n = A at *
  generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = G at *
  generalize I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 = H at *
  generalize I.fn .cot (e + f * x) = t at *
  generalize I.fn .csc (e + f * x) = u at *
  linear_combination (norm := (field_simp; ring)) (-(M * V * K) / (G ^ 2 * H ^ 2)) * key

theorem rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.body rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at hc hF
  have b0 : env "b" ≠ 0 := by
    intro h
    exact hc.2.2.1.1 h
  have hd := hF.mono fun v hv => (show (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .csc (env "e" + env "f" * v) by tauto)
  have hv := hasNonzeroDerivativeNear_cosecant (E := E) (a := env "e") (show env "f" ≠ 0 by tauto) hd
  simp only [rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hd.mono fun v hv => by slope_values [rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]; tauto, ((hv.const_mul b0).const_add (env "a")).congr fun v => by slope_values [rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]⟩
  · exact ⟨hd.mono fun v hv => by slope_values [rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]; tauto, ((hv.const_mul (neg_ne_zero.2 b0)).const_add (env "a")).congr fun v => by slope_values [rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]; ring⟩

theorem rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.heads rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.heads]) rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex (PositivityLaws.complex E) nonzeroDerivativeMapsAreOpen_complex (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule039PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]))

theorem rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P) (S : PositivityLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.conditions rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.body F' [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.conditions F' rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.result rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.integrals rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, -, ha, -, ⟨b0, hq⟩, -, f0, -⟩ := hc
  obtain ⟨⟨hs, hX⟩, -, hD⟩ := hF
  obtain ⟨z1, z2⟩ := hz
  have a0 : a ≠ 0 := (L.root_of_pos _ ha).2
  have hC : I.lt 0 (-1 * a * d * b⁻¹) := by
    have := S.sub _ _ hq
    rwa [show 0 - a * d * b⁻¹ = -1 * a * d * b⁻¹ by ring] at this
  have hk : I.lt 0 (-(d * b⁻¹)) := by
    have := S.mul _ _ (S.inv _ ha) hC
    rwa [show a⁻¹ * (-1 * a * d * b⁻¹) = (-(d * b⁻¹)) by field_simp] at this
  have k0 : (-(d * b⁻¹)) ≠ 0 := (L.root_of_pos _ hk).2
  have d0 : d ≠ 0 := fun h => k0 (by rw [h]; ring)
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FunctionHasDerivativeAt.cot L.fn hct rfl
  have D2 := FunctionHasDerivativeAt.csc L.fn hs rfl
  have q := L.fn.sq (e + f * x)
  have ut : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have u0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have X0 := L.pow.ne_zero _ _ z1
  have Y0 := L.pow.ne_zero _ _ z2
  have rX := L.root_of_half _ _ 1 z1 (by norm_num)
  have rY := L.root_of_half _ _ 1 z2 (by norm_num)
  have RX := L.root_sq _ rX
  have RY := L.root_sq _ rY
  have RX0 := L.root_ne_zero rX X0
  have RY0 := L.root_ne_zero rY Y0
  have F0 := mul_ne_zero (L.alg.ne_zero _ _ hX) (L.alg.ne_zero _ _ hD)
  have m0 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hXY : (a + b * I.fn .csc (e + f * x)) * (a + -1 * b * I.fn .csc (e + f * x)) = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    linear_combination I.fn .csc (e + f * x) ^ 2 * h1 - a ^ 2 * ut
  have t0 : I.fn .cot (e + f * x) ≠ 0 := fun h => mul_ne_zero X0 Y0 (by rw [hXY, h]; ring)
  have sl := logarithmic_derivative_div_two_sqrt_eq_zero (X' := b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (Y' := -1 * b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (t' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) X0 Y0 t0 hXY (by
      linear_combination -2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * h1 + 2 * a ^ 2 * I.fn .cot (e + f * x) * f * ut)
  have eD : d * I.fn .csc (e + f * x) = (-(d * b⁻¹)) * (-(b * I.fn .csc (e + f * x))) := by field_simp
  rw [eD] at hD F0 ⊢
  obtain ⟨v0, eP⟩ := U.mul_pow_of_int_or_pos L.alg (.inr hk) hD
  have V0 : (-(b * I.fn .csc (e + f * x))) ≠ 0 := neg_ne_zero.2 (mul_ne_zero b0 u0)
  have eA : (-1 * a * d * b⁻¹) = a * (-(d * b⁻¹)) := by ring
  have pC := L.powDefined_of_pos (p := n) hC
  have pA := L.powDefined_of_pos (p := n) ha
  have pA2 := L.powDefined_of_pos (p := n + -2) ha
  have eC : P.pow (-1 * a * d * b⁻¹) n = P.pow a n * P.pow (-(d * b⁻¹)) n := by
    rw [eA] at pC ⊢
    exact (U.mul_pow_of_int_or_pos L.alg (.inr ha) pC).2
  have A0 := L.alg.ne_zero _ _ pA
  have eA2 : P.pow a (n + -2) = P.pow a n * (a ^ 2)⁻¹ := by
    rw [show n + -2 = n + ((-2 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_add_int _ _ _ a0, zpow_neg]
    norm_cast
  obtain ⟨v1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) v0 v0 (by push_cast; ring)
  obtain ⟨p1, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * 2⁻¹) hX z1 (by push_cast; ring)
  have e3 : a + -1 * (a + b * I.fn .csc (e + f * x)) = (-(b * I.fn .csc (e + f * x))) := by ring
  have e4 : 2 * a + -1 * (a + b * I.fn .csc (e + f * x)) = a + -1 * b * I.fn .csc (e + f * x) := by ring
  rw [e3, e4]
  refine ⟨⟨hs, D2⟩, ⟨⟨p1, v1⟩, rY, RY0⟩, ⟨⟨⟨m0, ⟨⟨⟨m0, a0⟩, d0⟩, b0⟩, pC⟩, hct, t0, D1⟩, ⟨⟨⟨a0, pA2⟩, f0⟩, ⟨hs, X0, D2⟩, rX⟩, ⟨hs, Y0, D2⟩, rY⟩,
    sl, ?_, .inl F0⟩
  rw [e1, e2, eP, eC, eA2, L.pow_half _ X0]
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one]
  have key : I.root (a + b * I.fn .csc (e + f * x)) 2 ^ 2 * I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 ^ 2 = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    rw [RX, RY, hXY]
  generalize P.pow (a + b * I.fn .csc (e + f * x)) m = M at *
  generalize P.pow (-(b * I.fn .csc (e + f * x))) n = V at *
  generalize P.pow (-(d * b⁻¹)) n = K at *
  generalize P.pow a n = A at *
  generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = G at *
  generalize I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 = H at *
  generalize I.fn .cot (e + f * x) = t at *
  generalize I.fn .csc (e + f * x) = u at *
  linear_combination (norm := (field_simp; ring)) (-(M * V * K) / (G ^ 2 * H ^ 2)) * key

theorem rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.conditions rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.body rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected] at hc hF
  have b0 : env "b" ≠ 0 := by
    intro h
    exact hc.2.2.2.2.1.1 h
  have hd := hF.mono fun v hv => (show (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .csc (env "e" + env "f" * v) by tauto)
  have hv := hasNonzeroDerivativeNear_cosecant (E := E) (a := env "e") (show env "f" ≠ 0 by tauto) hd
  simp only [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hd.mono fun v hv => by slope_values [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected]; tauto, ((hv.const_mul b0).const_add (env "a")).congr fun v => by slope_values [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected]⟩
  · exact ⟨hd.mono fun v hv => by slope_values [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected]; tauto, ((hv.const_mul (neg_ne_zero.2 b0)).const_add (env "a")).congr fun v => by slope_values [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected]; ring⟩

theorem rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.heads rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.heads]) rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected_branch_cuts_thin_complex
    fun E => rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex (PositivityLaws.complex E) nonzeroDerivativeMapsAreOpen_complex (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected]))

end OSR.Rubi
