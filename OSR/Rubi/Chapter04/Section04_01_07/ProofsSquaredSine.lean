module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules006To068
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.7: the substitution sin(e + f x)^2 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.conditions rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.body rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.result rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.integrals rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution] at hc h0 ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨M, hM'⟩, ⟨N, hN⟩, ⟨hd, hφ⟩, f0, -⟩ := hc
  generalize I.ext.fn "ff" [e, f] = φ at *
  obtain rfl : m = ((2 * M + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hM'
  obtain rfl : n = ((2 * N : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN
  refine ⟨P.pow φ (((M + 1 : ℤ) : 𝕜)) * (2 * f)⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hT, hm⟩, -, hB⟩ := hF
  have c0 := L.fn.tan_ne _ hT
  have T0 := L.pow.ne_zero _ _ hm
  have q := L.fn.sq (e + f * x)
  have E1 : (((2 * M + 1 : ℤ) : 𝕜) + 1) * 2⁻¹ = ((M + 1 : ℤ) : 𝕜) := by push_cast at hM' ⊢; linear_combination hM'
  have E2 : 1 + -1 * φ * (I.sin (e + f * x) ^ 2 * φ⁻¹) = I.cos (e + f * x) ^ 2 := by field_simp; linear_combination -q
  rw [E1, E2, hM', hN]
  rw [L.fn.tan_eq] at T0
  have s0 := left_ne_zero_of_mul T0
  have W0 : I.sin (e + f * x) ^ 2 * φ⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero 2 s0) (inv_ne_zero hφ)
  have E3 : b * P.pow φ N * P.pow (I.sin (e + f * x) ^ 2 * φ⁻¹) N = b * P.pow (I.sin (e + f * x)) ((2 * N : ℤ) : 𝕜) := by
    simp only [L.pow.pow_int]
    have := zpow_ne_zero N hφ
    rw [mul_zpow, inv_zpow, show I.sin (e + f * x) ^ (2 * N) = (I.sin (e + f * x) ^ 2) ^ N by rw [zpow_mul]; norm_cast]
    field_simp
  rw [E3]
  have C2 := pow_ne_zero 2 c0
  refine ⟨⟨hd, hφ⟩, ⟨⟨L.pow.int_defined _ _ W0, ⟨⟨hd, L.pow.int_defined _ _ hφ⟩, L.pow.int_defined _ _ W0⟩, hB⟩,
    ⟨hd, L.pow.int_defined _ _ C2⟩, ?_⟩, ⟨⟨hd, L.pow.int_defined _ _ hφ⟩, mul_ne_zero two_ne_zero f0⟩, rfl, ?_, ?_⟩
  · rw [L.pow.pow_int]
    exact zpow_ne_zero _ C2
  · generalize P.pow (b * P.pow (I.sin (e + f * x)) ((2 * N : ℤ) : 𝕜)) p = X
    simp only [L.pow.pow_int, L.fn.tan_eq]
    rw [zpow_add_one₀ hφ, zpow_add_one₀ C2, zpow_add_one₀ T0, mul_zpow (I.sin (e + f * x) ^ 2), inv_zpow,
      show (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) ^ (2 * M) = (I.sin (e + f * x) ^ 2) ^ M * ((I.cos (e + f * x) ^ 2) ^ M)⁻¹ by
        rw [zpow_mul, ← inv_zpow, ← mul_zpow]; norm_cast; rw [mul_pow, inv_pow]]
    have := zpow_ne_zero M hφ
    have := zpow_ne_zero M C2
    generalize (I.sin (e + f * x) ^ 2) ^ M = Y
    field_simp
  · rw [pow_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0) (mul_ne_zero c0 f0)) (inv_ne_zero hφ)

theorem rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.conditions rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.body rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.result rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.integrals rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨M, hM'⟩, ⟨N, hN⟩, ⟨hd, hφ⟩, f0, -⟩ := hc
  generalize I.ext.fn "ff" [e, f] = φ at *
  obtain rfl : m = ((2 * M + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hM'
  obtain rfl : n = ((2 * N : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN
  refine ⟨P.pow φ (((M + 1 : ℤ) : 𝕜)) * (2 * f)⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hT, hm⟩, -, hB⟩ := hF
  have c0 := L.fn.tan_ne _ hT
  have T0 := L.pow.ne_zero _ _ hm
  have q := L.fn.sq (e + f * x)
  have E1 : (((2 * M + 1 : ℤ) : 𝕜) + 1) * 2⁻¹ = ((M + 1 : ℤ) : 𝕜) := by push_cast at hM' ⊢; linear_combination hM'
  have E2 : 1 + -1 * φ * (I.sin (e + f * x) ^ 2 * φ⁻¹) = I.cos (e + f * x) ^ 2 := by field_simp; linear_combination -q
  rw [E1, E2, hM', hN]
  rw [L.fn.tan_eq] at T0
  have s0 := left_ne_zero_of_mul T0
  have W0 : I.sin (e + f * x) ^ 2 * φ⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero 2 s0) (inv_ne_zero hφ)
  have E3 : a + b * P.pow φ N * P.pow (I.sin (e + f * x) ^ 2 * φ⁻¹) N = a + b * P.pow (I.sin (e + f * x)) ((2 * N : ℤ) : 𝕜) := by
    simp only [L.pow.pow_int]
    have := zpow_ne_zero N hφ
    rw [mul_zpow, inv_zpow, show I.sin (e + f * x) ^ (2 * N) = (I.sin (e + f * x) ^ 2) ^ N by rw [zpow_mul]; norm_cast]
    field_simp
  rw [E3]
  have C2 := pow_ne_zero 2 c0
  refine ⟨⟨hd, hφ⟩, ⟨⟨L.pow.int_defined _ _ W0, ⟨⟨hd, L.pow.int_defined _ _ hφ⟩, L.pow.int_defined _ _ W0⟩, hB⟩,
    ⟨hd, L.pow.int_defined _ _ C2⟩, ?_⟩, ⟨⟨hd, L.pow.int_defined _ _ hφ⟩, mul_ne_zero two_ne_zero f0⟩, rfl, ?_, ?_⟩
  · rw [L.pow.pow_int]
    exact zpow_ne_zero _ C2
  · generalize P.pow (a + b * P.pow (I.sin (e + f * x)) ((2 * N : ℤ) : 𝕜)) p = X
    simp only [L.pow.pow_int, L.fn.tan_eq]
    rw [zpow_add_one₀ hφ, zpow_add_one₀ C2, zpow_add_one₀ T0, mul_zpow (I.sin (e + f * x) ^ 2), inv_zpow,
      show (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) ^ (2 * M) = (I.sin (e + f * x) ^ 2) ^ M * ((I.cos (e + f * x) ^ 2) ^ M)⁻¹ by
        rw [zpow_mul, ← inv_zpow, ← mul_zpow]; norm_cast; rw [mul_pow, inv_pow]]
    have := zpow_ne_zero M hφ
    have := zpow_ne_zero M C2
    generalize (I.sin (e + f * x) ^ 2) ^ M = Y
    field_simp
  · rw [pow_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0) (mul_ne_zero c0 f0)) (inv_ne_zero hφ)

theorem rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.heads rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.heads], fun E _ => rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.heads rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.heads], fun E _ => rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ => rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ => rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
