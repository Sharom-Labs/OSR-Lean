module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRule009CscPowerTimesSecPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRule010CscPowerTimesSecPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules002To004OfSecPowerAndCscPowerBySubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules005To006OfCscPowerAndSecPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules007To008OfCscPowerAndSecPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules011To013OfCscPowerAndSecPowerByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules014To020OfPowersOfSecAndCsc -- shake: keep (proof discovery)
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.0.3: substitutions that need no branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution.conditions rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution.body rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution.result rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution.integrals rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution] at hc h0 ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩, ⟨J, hJ⟩, f0, -⟩ := hc
  obtain rfl : B = 2 * J - A := by
    have : ((A + B : ℤ) : 𝕜) = ((2 * J : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hJ
    have := Int.cast_injective this
    omega
  refine ⟨1 * f⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hs, -⟩, hc, -⟩ := hF
  have s0 := L.fn.csc_ne _ hs
  have c0 := L.fn.sec_ne _ hc
  have hT := L.fn.tan_of _ c0
  have q := L.fn.sq (e + f * x)
  have i0 := inv_ne_zero c0
  have E1 : 1 + I.tan (e + f * x) ^ 2 = (I.cos (e + f * x))⁻¹ ^ 2 := by
    rw [L.fn.tan_eq]
    linear_combination (norm := (field_simp; ring)) (1 / I.cos (e + f * x) ^ 2) * q
  have T0 : I.tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero s0 i0
  rw [E1, hJ, show (J : 𝕜) + -1 = ((J - 1 : ℤ) : 𝕜) by push_cast; ring]
  have D2 := pow_ne_zero 2 i0
  refine ⟨⟨hT, FunctionHasDerivativeAt.tan L.fn hT rfl⟩, ⟨L.pow.int_defined _ _ D2, L.pow.int_defined _ _ T0, L.alg.ne_zero _ _ (L.pow.int_defined _ _ T0)⟩, f0, rfl, ?_, mul_ne_zero D2 f0⟩
  simp only [L.pow.pow_int, L.fn.tan_eq, L.fn.csc_eq, L.fn.sec_eq]
  rw [zpow_sub_one₀ D2, zpow_sub₀ i0, zpow_mul, zpow_ofNat, mul_zpow, inv_zpow (I.sin (e + f * x))]
  have z1 := zpow_ne_zero A s0
  have z2 := zpow_ne_zero A i0
  generalize ((I.cos (e + f * x))⁻¹ ^ 2) ^ J = Z
  generalize (I.cos (e + f * x))⁻¹ ^ A = Z2 at *
  generalize I.sin (e + f * x) ^ A = Z1 at *
  generalize (I.cos (e + f * x))⁻¹ = D at *
  field_simp

theorem rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
