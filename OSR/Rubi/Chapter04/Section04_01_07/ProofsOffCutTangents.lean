module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutTangents
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.IsolatedCutPoints
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.7: tangent substitutions and factors, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.int 0)), ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  have c0 : I.cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hz.1
  obtain ⟨⟨N, hN'⟩, hφ', f0⟩ := hc
  have hD := hz.2
  have A0 := L.pow.ne_zero _ _ hF
  have D0 := L.pow.ne_zero _ _ hD
  have hT := L.fn.tan_of _ c0
  have hs := L.fn.sec_of _ c0
  have g1 := FunctionHasDerivativeAt.sec L.fn hs rfl
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have v0 := L.fn.sec_ne_zero hs
  have q := L.fn.sq (e + f * x)
  have eV : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; linear_combination -q
  have eU : 1 + I.tan (e + f * x) ^ 2 = (I.cos (e + f * x))⁻¹ ^ 2 := by rw [← eV, L.fn.sec_eq]
  have U0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := eV ▸ pow_ne_zero 2 v0
  have hφ := hφ'.1
  have φ0 := hφ'.2
  generalize I.ext.fn "ff" [e, f] = φ at *
  have s1 : ∀ y, y * φ ^ 2 * (I.tan (e + f * x) * φ⁻¹) ^ 2 = y * I.tan (e + f * x) ^ 2 := fun y => by field_simp
  have s2 : ∀ y, y * φ ^ 4 * (I.tan (e + f * x) * φ⁻¹) ^ 4 = y * I.tan (e + f * x) ^ 4 := fun y => by field_simp
  have s3 : φ ^ 2 * (I.tan (e + f * x) * φ⁻¹) ^ 2 = I.tan (e + f * x) ^ 2 := by field_simp
  have s4 : ∀ y, y * φ * (I.tan (e + f * x) * φ⁻¹) = y * I.tan (e + f * x) := fun y => by field_simp
  have j0 : (1 + I.tan (e + f * x) ^ 2) * f * φ⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero U0 f0) (inv_ne_zero φ0)
  simp only [s1, s2, s3, s4]
  have hDp : P.powDefined (a + 2 * a * I.tan (e + f * x) ^ 2 + (a + b) * I.tan (e + f * x) ^ 4) p := by
    have := L.pow.shift_defined _ _ N hD
    rwa [← hN', show (2 : 𝕜)⁻¹ + (p + -1 * 2⁻¹) = p by ring] at this
  have E1 : 2 * p + 1 = ((2 * N + 2 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN'
  have E2 : 2 * p = ((2 * N + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN'
  have eN : (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 2) = (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 1) * (1 + I.tan (e + f * x) ^ 2) := by
    rw [← zpow_add_one₀ U0]; ring_nf
  refine ⟨⟨⟨hT, hφ, φ0⟩, g2⟩, ⟨⟨⟨hφ, hφ⟩, hDp⟩, ⟨hφ, E1 ▸ L.pow.int_defined _ _ U0⟩, ?_⟩,
    ⟨⟨⟨⟨hφ, φ0⟩, A0, hF⟩, ⟨hs, v0, g1⟩, E2 ▸ L.pow.int_defined _ _ (pow_ne_zero 2 v0)⟩, f0, ⟨⟨hT, hT⟩, D0, g2, g2⟩, hDp⟩, ?_, ?_, .inr (.inl j0)⟩
  · rw [E1, L.pow.pow_int]
    exact zpow_ne_zero _ U0
  · have eD : a + 2 * a * I.tan (e + f * x) ^ 2 + (a + b) * I.tan (e + f * x) ^ 4 = (a + b * I.sin (e + f * x) ^ 4) * (I.cos (e + f * x))⁻¹ ^ 4 := by
      rw [L.fn.tan_eq]
      field_simp
      linear_combination a * (I.sin (e + f * x) ^ 2 + I.cos (e + f * x) ^ 2 + 1) * q
    rw [eD, eU, L.fn.sec_eq, L.fn.tan_eq]
    obtain ⟨W, hW⟩ : ∃ W, W = a + b * I.sin (e + f * x) ^ 4 := ⟨_, rfl⟩
    rw [← hW] at A0 ⊢
    generalize I.sin (e + f * x) = s at *
    generalize I.cos (e + f * x) = c at *
    field_simp
    grind
  · rw [E1, E2, eV, L.pow.pow_int, L.pow.pow_int, eN]
    have X0 := L.alg.ne_zero _ _ hF
    have Y0 := L.alg.ne_zero _ _ hDp
    have Z0 := zpow_ne_zero (2 * N + 1) U0
    generalize P.pow (a + b * I.sin (e + f * x) ^ 4) p = X at *
    generalize P.pow (a + 2 * a * I.tan (e + f * x) ^ 2 + (a + b) * I.tan (e + f * x) ^ 4) p = Y at *
    generalize (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 1) = Z at *
    generalize 1 + I.tan (e + f * x) ^ 2 = U at *
    field_simp

theorem rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env v => (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v)) (fun env hc t _ => ?_)
    fun env hc t h0 hF e he => ?_
  · slope_values [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc
    exact L.fn.eventually_cos_linear_ne_zero _ (by tauto) t
  slope_values [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF
  have f0 : env "f" ≠ 0 := by tauto
  have hd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v) ≠ 0 :=
    ((L.fn.cos _).continuousAt.comp (f := fun v => env "e" + env "f" * v) (by fun_prop)).eventually_ne h0
  have hd' := hd.mono fun v hv => L.fn.tan_of _ hv
  have h1 : 2 * env "a" ≠ 0 ∨ env "a" + env "b" ≠ 0 := by
    by_contra! h
    have a0 : env "a" = 0 := by simpa using h.1
    refine L.pow.ne_zero _ _ (hF.self_of_nhds) ?_
    rw [a0, show env "b" = 0 by simpa [a0] using h.2]
    ring
  simp only [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hd'.mono fun v hv => by
      slope_values [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      simp only [hv, true_and, and_self],
    (hasNonzeroDerivativeNear_tangent_quartic (a := env "a") f0 h1 hd').congr fun v => by
      slope_values [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts]
      ring⟩

theorem rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex_cons_of_ne_zero _ (List.mem_cons_self ..) (fun ρ h => by
        slope_values [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at h ⊢
        exact (InterpretationLaws.complexWithHeads E).fn.tan_ne _ (by tauto)) (by simp [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.int 0)), ((.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.int 2))) (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  have c0 : I.cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hz.1
  obtain ⟨⟨M, hM'⟩, ⟨N, hN'⟩, hφ', f0⟩ := hc
  have hD := hz.2
  have hm := hF.1
  have S0 := L.pow.ne_zero _ _ hm
  obtain rfl : m = ((2 * M : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hM'
  have A0 := L.pow.ne_zero _ _ hF.2
  have D0 := L.pow.ne_zero _ _ hD
  have hT := L.fn.tan_of _ c0
  have hs := L.fn.sec_of _ c0
  have g1 := FunctionHasDerivativeAt.sec L.fn hs rfl
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have v0 := L.fn.sec_ne_zero hs
  have q := L.fn.sq (e + f * x)
  have eV : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; linear_combination -q
  have eU : 1 + I.tan (e + f * x) ^ 2 = (I.cos (e + f * x))⁻¹ ^ 2 := by rw [← eV, L.fn.sec_eq]
  have U0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := eV ▸ pow_ne_zero 2 v0
  have hφ := hφ'.1
  have φ0 := hφ'.2
  generalize I.ext.fn "ff" [e, f] = φ at *
  have s1 : ∀ y, y * φ ^ 2 * (I.tan (e + f * x) * φ⁻¹) ^ 2 = y * I.tan (e + f * x) ^ 2 := fun y => by field_simp
  have s2 : ∀ y, y * φ ^ 4 * (I.tan (e + f * x) * φ⁻¹) ^ 4 = y * I.tan (e + f * x) ^ 4 := fun y => by field_simp
  have s3 : φ ^ 2 * (I.tan (e + f * x) * φ⁻¹) ^ 2 = I.tan (e + f * x) ^ 2 := by field_simp
  have s4 : ∀ y, y * φ * (I.tan (e + f * x) * φ⁻¹) = y * I.tan (e + f * x) := fun y => by field_simp
  have j0 : (1 + I.tan (e + f * x) ^ 2) * f * φ⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero U0 f0) (inv_ne_zero φ0)
  simp only [s1, s2, s3, s4]
  have hDp : P.powDefined (a * (1 + I.tan (e + f * x) ^ 2) ^ 2 + b * I.tan (e + f * x) ^ 4) p := by
    have := L.pow.shift_defined _ _ N hD
    rwa [← hN', show (2 : 𝕜)⁻¹ + (p + -1 * 2⁻¹) = p by ring] at this
  have E1 : 2 * p + 1 = ((2 * N + 2 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN'
  have E2 : 2 * p = ((2 * N + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN'
  have eN : (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 2) = (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 1) * (1 + I.tan (e + f * x) ^ 2) := by
    rw [← zpow_add_one₀ U0]; ring_nf
  have T0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero S0 (inv_ne_zero c0)
  have E3 : ((2 * M : ℤ) : 𝕜) * 2⁻¹ + 2 * p + 1 = ((M + (2 * N + 2) : ℤ) : 𝕜) := by push_cast at hM' ⊢; linear_combination hM' + 2 * hN'
  have E4 : ((2 * M : ℤ) : 𝕜) + 1 = ((2 * M + 1 : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨⟨⟨hT, hφ, φ0⟩, g2⟩, ⟨⟨L.pow.int_defined _ _ (mul_ne_zero T0 (inv_ne_zero φ0)), ⟨hφ, hφ⟩, hDp⟩, ⟨hφ, E3 ▸ L.pow.int_defined _ _ U0⟩, ?_⟩,
    ⟨⟨⟨⟨⟨hφ, φ0⟩, E4 ▸ L.pow.int_defined _ _ φ0⟩, A0, hF.2⟩, ⟨hs, v0, g1⟩, E2 ▸ L.pow.int_defined _ _ (pow_ne_zero 2 v0)⟩, f0, ⟨⟨hT, hT⟩, D0, g2, g2⟩, hDp⟩, ?_, ?_, .inr (.inl j0)⟩
  · rw [E3, L.pow.pow_int]
    exact zpow_ne_zero _ U0
  · have eD : a * (1 + I.tan (e + f * x) ^ 2) ^ 2 + b * I.tan (e + f * x) ^ 4 = (a + b * I.sin (e + f * x) ^ 4) * (I.cos (e + f * x))⁻¹ ^ 4 := by
      rw [eU, L.fn.tan_eq]
      field_simp
      
    rw [eD, eU, L.fn.sec_eq, L.fn.tan_eq]
    obtain ⟨W, hW⟩ : ∃ W, W = a + b * I.sin (e + f * x) ^ 4 := ⟨_, rfl⟩
    rw [← hW] at A0 ⊢
    generalize I.sin (e + f * x) = s at *
    generalize I.cos (e + f * x) = c at *
    refine Eq.trans (b := 4 * p * f * s * (c * W)⁻¹ * (b * s ^ 2 * c ^ 2 + W - (a + b * s ^ 2))) (by field_simp; ring) ?_
    rw [hW, show b * s ^ 2 * c ^ 2 + (a + b * s ^ 4) - (a + b * s ^ 2) = 0 by linear_combination b * s ^ 2 * q, mul_zero]
  · have eM : (1 + I.tan (e + f * x) ^ 2) ^ M = (I.cos (e + f * x) ^ (2 * M))⁻¹ := by
      rw [eU, zpow_mul, ← inv_zpow]; norm_cast; rw [inv_pow]
    rw [E3, E4, E2, eV]
    simp only [L.pow.pow_int]
    rw [zpow_add₀ U0 M (2 * N + 2), eN, eM, mul_zpow, zpow_add_one₀ φ0, inv_zpow, L.fn.tan_eq, mul_zpow, inv_zpow, ← L.fn.tan_eq]
    have X0 := L.alg.ne_zero _ _ hF.2
    have Y0 := L.alg.ne_zero _ _ hDp
    have Z0 := zpow_ne_zero (2 * N + 1) U0
    have C0 := zpow_ne_zero (2 * M) c0
    have F0 := zpow_ne_zero (2 * M) φ0
    generalize P.pow (a + b * I.sin (e + f * x) ^ 4) p = X at *
    generalize P.pow (a * (1 + I.tan (e + f * x) ^ 2) ^ 2 + b * I.tan (e + f * x) ^ 4) p = Y at *
    generalize (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 1) = Z at *
    generalize 1 + I.tan (e + f * x) ^ 2 = U at *
    generalize I.cos (e + f * x) ^ (2 * M) = C at *
    generalize φ ^ (2 * M) = G at *
    field_simp

theorem rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env v => (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v)) (fun env hc t _ => ?_)
    fun env hc t h0 hF e he => ?_
  · slope_values [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc
    exact L.fn.eventually_cos_linear_ne_zero _ (by tauto) t
  slope_values [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF
  have f0 : env "f" ≠ 0 := by tauto
  have hd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v) ≠ 0 :=
    ((L.fn.cos _).continuousAt.comp (f := fun v => env "e" + env "f" * v) (by fun_prop)).eventually_ne h0
  have hd' := hd.mono fun v hv => L.fn.tan_of _ hv
  have h1 : 2 * env "a" ≠ 0 ∨ env "a" + env "b" ≠ 0 := by
    by_contra! h
    have a0 : env "a" = 0 := by simpa using h.1
    refine L.pow.ne_zero _ _ (hF.self_of_nhds.2) ?_
    rw [a0, show env "b" = 0 by simpa [a0] using h.2]
    ring
  simp only [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hd'.mono fun v hv => by
      slope_values [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      simp only [hv, true_and, and_self],
    (hasNonzeroDerivativeNear_tangent_quartic (a := env "a") f0 h1 hd').congr fun v => by
      slope_values [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts]
      ring⟩

theorem rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex_cons_of_ne_zero _ (List.mem_cons_self ..) (fun ρ h => by
        slope_values [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at h ⊢
        exact (InterpretationLaws.complexWithHeads E).fn.tan_ne _ (by tauto)) (by simp [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.int 0)), ((.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.int 2))) (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  have c0 : I.cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hz.1
  obtain ⟨⟨N, hN'⟩, hφ', f0⟩ := hc
  have hD := hz.2
  have hm := hF.1.2
  have A0 := L.pow.ne_zero _ _ hF.2
  have D0 := L.pow.ne_zero _ _ hD
  have hT := L.fn.tan_of _ c0
  have hs := L.fn.sec_of _ c0
  have g1 := FunctionHasDerivativeAt.sec L.fn hs rfl
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have v0 := L.fn.sec_ne_zero hs
  have q := L.fn.sq (e + f * x)
  have eV : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; linear_combination -q
  have eU : 1 + I.tan (e + f * x) ^ 2 = (I.cos (e + f * x))⁻¹ ^ 2 := by rw [← eV, L.fn.sec_eq]
  have U0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := eV ▸ pow_ne_zero 2 v0
  have hφ := hφ'.1
  have φ0 := hφ'.2
  generalize I.ext.fn "ff" [e, f] = φ at *
  have s1 : ∀ y, y * φ ^ 2 * (I.tan (e + f * x) * φ⁻¹) ^ 2 = y * I.tan (e + f * x) ^ 2 := fun y => by field_simp
  have s2 : ∀ y, y * φ ^ 4 * (I.tan (e + f * x) * φ⁻¹) ^ 4 = y * I.tan (e + f * x) ^ 4 := fun y => by field_simp
  have s3 : φ ^ 2 * (I.tan (e + f * x) * φ⁻¹) ^ 2 = I.tan (e + f * x) ^ 2 := by field_simp
  have s4 : ∀ y, y * φ * (I.tan (e + f * x) * φ⁻¹) = y * I.tan (e + f * x) := fun y => by field_simp
  have j0 : (1 + I.tan (e + f * x) ^ 2) * f * φ⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero U0 f0) (inv_ne_zero φ0)
  simp only [s1, s2, s3, s4]
  have hDp : P.powDefined (a * (1 + I.tan (e + f * x) ^ 2) ^ 2 + b * I.tan (e + f * x) ^ 4) p := by
    have := L.pow.shift_defined _ _ N hD
    rwa [← hN', show (2 : 𝕜)⁻¹ + (p + -1 * 2⁻¹) = p by ring] at this
  have E1 : 2 * p + 1 = ((2 * N + 2 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN'
  have E2 : 2 * p = ((2 * N + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN'
  have eN : (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 2) = (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 1) * (1 + I.tan (e + f * x) ^ 2) := by
    rw [← zpow_add_one₀ U0]; ring_nf
  refine ⟨⟨⟨hT, hφ, φ0⟩, g2⟩, ⟨⟨⟨hφ, hm⟩, ⟨hφ, hφ⟩, hDp⟩, ⟨hφ, E1 ▸ L.pow.int_defined _ _ U0⟩, ?_⟩,
    ⟨⟨⟨⟨hφ, φ0⟩, A0, hF.2⟩, ⟨hs, v0, g1⟩, E2 ▸ L.pow.int_defined _ _ (pow_ne_zero 2 v0)⟩, f0, ⟨⟨hT, hT⟩, D0, g2, g2⟩, hDp⟩, ?_, ?_, .inr (.inl j0)⟩
  · rw [E1, L.pow.pow_int]
    exact zpow_ne_zero _ U0
  · have eD : a * (1 + I.tan (e + f * x) ^ 2) ^ 2 + b * I.tan (e + f * x) ^ 4 = (a + b * I.sin (e + f * x) ^ 4) * (I.cos (e + f * x))⁻¹ ^ 4 := by
      rw [eU, L.fn.tan_eq]
      field_simp
      
    rw [eD, eU, L.fn.sec_eq, L.fn.tan_eq]
    obtain ⟨W, hW⟩ : ∃ W, W = a + b * I.sin (e + f * x) ^ 4 := ⟨_, rfl⟩
    rw [← hW] at A0 ⊢
    generalize I.sin (e + f * x) = s at *
    generalize I.cos (e + f * x) = c at *
    refine Eq.trans (b := 4 * p * f * s * (c * W)⁻¹ * (b * s ^ 2 * c ^ 2 + W - (a + b * s ^ 2))) (by field_simp; ring) ?_
    rw [hW, show b * s ^ 2 * c ^ 2 + (a + b * s ^ 4) - (a + b * s ^ 2) = 0 by linear_combination b * s ^ 2 * q, mul_zero]
  · rw [E1, E2, eV, L.pow.pow_int, L.pow.pow_int, eN]
    have X0 := L.alg.ne_zero _ _ hF.2
    have Y0 := L.alg.ne_zero _ _ hDp
    have Z0 := zpow_ne_zero (2 * N + 1) U0
    generalize P.pow (a + b * I.sin (e + f * x) ^ 4) p = X at *
    generalize P.pow (a * (1 + I.tan (e + f * x) ^ 2) ^ 2 + b * I.tan (e + f * x) ^ 4) p = Y at *
    generalize (1 + I.tan (e + f * x) ^ 2) ^ (2 * N + 1) = Z at *
    generalize 1 + I.tan (e + f * x) ^ 2 = U at *
    field_simp

theorem rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env v => (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v)) (fun env hc t _ => ?_)
    fun env hc t h0 hF e he => ?_
  · slope_values [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc
    exact L.fn.eventually_cos_linear_ne_zero _ (by tauto) t
  slope_values [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF
  have f0 : env "f" ≠ 0 := by tauto
  have hd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v) ≠ 0 :=
    ((L.fn.cos _).continuousAt.comp (f := fun v => env "e" + env "f" * v) (by fun_prop)).eventually_ne h0
  have hd' := hd.mono fun v hv => L.fn.tan_of _ hv
  have h1 : 2 * env "a" ≠ 0 ∨ env "a" + env "b" ≠ 0 := by
    by_contra! h
    have a0 : env "a" = 0 := by simpa using h.1
    refine L.pow.ne_zero _ _ (hF.self_of_nhds.2) ?_
    rw [a0, show env "b" = 0 by simpa [a0] using h.2]
    ring
  simp only [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hd'.mono fun v hv => by
      slope_values [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      simp only [hv, true_and, and_self],
    (hasNonzeroDerivativeNear_tangent_quartic (a := env "a") f0 h1 hd').congr fun v => by
      slope_values [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts]
      ring⟩

theorem rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex_cons_of_ne_zero _ (List.mem_cons_self ..) (fun ρ h => by
        slope_values [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at h ⊢
        exact (InterpretationLaws.complexWithHeads E).fn.tan_ne _ (by tauto)) (by simp [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.int 0)), ((.app2 .add (.var "a") (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))), (.var "p")),
      ((.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.var "p"))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "A" = A, env "B" = B at *
  have c0 : I.cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hz.1
  obtain ⟨hφ', f0, -⟩ := hc
  have hD := hz.2.1
  have hV := hz.2.2
  have A0 := L.pow.ne_zero _ _ hF
  have D0 := L.pow.ne_zero _ _ hD
  have hT := L.fn.tan_of _ c0
  have hs := L.fn.sec_of _ c0
  have g1 := FunctionHasDerivativeAt.sec L.fn hs rfl
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have v0 := L.fn.sec_ne_zero hs
  have q := L.fn.sq (e + f * x)
  have eV : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; linear_combination -q
  have eU : 1 + I.tan (e + f * x) ^ 2 = (I.cos (e + f * x))⁻¹ ^ 2 := by rw [← eV, L.fn.sec_eq]
  have U0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := eV ▸ pow_ne_zero 2 v0
  have hφ := hφ'.1
  have φ0 := hφ'.2
  generalize I.ext.fn "ff" [e, f] = φ at *
  have s1 : ∀ y, y * φ ^ 2 * (I.tan (e + f * x) * φ⁻¹) ^ 2 = y * I.tan (e + f * x) ^ 2 := fun y => by field_simp
  have s2 : ∀ y, y * φ ^ 4 * (I.tan (e + f * x) * φ⁻¹) ^ 4 = y * I.tan (e + f * x) ^ 4 := fun y => by field_simp
  have s3 : φ ^ 2 * (I.tan (e + f * x) * φ⁻¹) ^ 2 = I.tan (e + f * x) ^ 2 := by field_simp
  have s4 : ∀ y, y * φ * (I.tan (e + f * x) * φ⁻¹) = y * I.tan (e + f * x) := fun y => by field_simp
  have j0 : (1 + I.tan (e + f * x) ^ 2) * f * φ⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero U0 f0) (inv_ne_zero φ0)
  simp only [s1, s2, s3, s4]
  have hU : P.powDefined (1 + I.tan (e + f * x) ^ 2) p := eV ▸ hV
  have E1 : p + 2 = p + ((2 : ℤ) : 𝕜) := by push_cast; ring
  have hU2 := L.pow.shift_defined _ _ 2 hU
  have eU2 := L.pow.pow_add_int _ p 2 U0
  rw [← E1] at hU2 eU2
  refine ⟨⟨⟨hT, hφ, φ0⟩, g2⟩, ⟨⟨⟨hφ, hD⟩, hφ⟩, ⟨hφ, hU2⟩, L.alg.ne_zero _ _ hU2⟩,
    ⟨⟨⟨⟨hφ, φ0⟩, A0, hF⟩, ⟨hs, v0, g1⟩, hV⟩, f0, ⟨hT, D0, g2⟩, hD⟩, ?_, ?_, .inr (.inl j0)⟩
  · have eD : a + (a + b) * I.tan (e + f * x) ^ 2 = (a + b * I.sin (e + f * x) ^ 2) * (I.cos (e + f * x))⁻¹ ^ 2 := by
      rw [L.fn.tan_eq]
      field_simp
      linear_combination a * q
    rw [eD, eU, L.fn.sec_eq, L.fn.tan_eq]
    obtain ⟨W, hW⟩ : ∃ W, W = a + b * I.sin (e + f * x) ^ 2 := ⟨_, rfl⟩
    rw [← hW] at A0 ⊢
    generalize I.sin (e + f * x) = s at *
    generalize I.cos (e + f * x) = c at *
    field_simp
    grind
  · have eR : A + (A + B) * I.tan (e + f * x) ^ 2 = (A + B * I.sin (e + f * x) ^ 2) * (1 + I.tan (e + f * x) ^ 2) := by
      rw [eU, L.fn.tan_eq]; field_simp; linear_combination A * q
    rw [eU2, eV, eR, zpow_ofNat]
    have X0 := L.alg.ne_zero _ _ hF
    have Y0 := L.alg.ne_zero _ _ hD
    have Z0 := L.alg.ne_zero _ _ hU
    generalize P.pow (a + b * I.sin (e + f * x) ^ 2) p = X at *
    generalize P.pow (a + (a + b) * I.tan (e + f * x) ^ 2) p = Y at *
    generalize P.pow (1 + I.tan (e + f * x) ^ 2) p = Z at *
    generalize 1 + I.tan (e + f * x) ^ 2 = U at *
    field_simp

theorem rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env v => (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v)) (fun env hc t _ => ?_)
    fun env hc t h0 hF e he => ?_
  · slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc
    exact L.fn.eventually_cos_linear_ne_zero _ (by tauto) t
  slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF
  have f0 : env "f" ≠ 0 := by tauto
  have hd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v) ≠ 0 :=
    ((L.fn.cos _).continuousAt.comp (f := fun v => env "e" + env "f" * v) (by fun_prop)).eventually_ne h0
  have hd' := hd.mono fun v hv => L.fn.tan_of _ hv
  have h1 : env "a" + env "b" ≠ 0 ∨ (0 : ℂ) ≠ 0 := .inl (by tauto)
  simp only [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hd'.mono fun v hv => by
        slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
        simp only [hv, true_and, and_self],
      (hasNonzeroDerivativeNear_tangent_quartic (a := env "a") f0 h1 hd').congr fun v => by
        slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
        ring⟩
  · exact ⟨hd.mono fun v hv => by
        slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
        exact L.fn.sec_of _ hv,
      HasNonzeroDerivativeNear.congr_near (hasNonzeroDerivativeNear_tangent_quartic (a := 1) (b := 1) (c := 0) (e := env "e") f0 (.inl one_ne_zero) hd') (hd.mono fun v hv => by
        slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
        rw [L.fn.sec_eq, L.fn.tan_eq]
        have q := L.fn.sq (env "e" + env "f" * v)
        field_simp
        linear_combination -(FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v) ^ 2 * q)⟩

theorem rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex_cons_of_ne_zero _ (List.mem_cons_self ..) (fun ρ h => by
        slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at h ⊢
        exact (InterpretationLaws.complexWithHeads E).fn.tan_ne _ (by tauto)) (by simp [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
