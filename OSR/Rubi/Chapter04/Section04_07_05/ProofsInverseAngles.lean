module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedInverseAngles
public import OSR.Toolkit.InverseAngles
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section

/-! # Rubi section 4.7.5: substitutions with an inverse trigonometric function of the new variable -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AT : TrigOfMultipleArctanTanLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.conditions F' rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.result rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) := by linear_combination 2 * hjn
    have q0 := L.fn.sq (c + d * x)
    have hC : I.cos (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0
      generalize I.cos (c + d * x) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    have em : I.sin ((2 * (jm : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.sin ((2 * (jm : 𝕜)) * (c + d * x)) := (AT.even _ hC jm).1
    have en : I.sin ((2 * (jn : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.sin ((2 * (jn : 𝕜)) * (c + d * x)) := (AT.even _ hC jn).1
    rw [em, en]
    refine ⟨⟨L.fn.tan_of _ hC, FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, hF⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (c + d * x) = T at *
      field_simp at h
      grind

theorem rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.body rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero] at hc' hF
  simp only [rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero]⟩

theorem rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero .real := .of_off_all_cuts_real <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero.heads]) rubi04_07_05Rule001SinPowerSubstitutionWhereCosNonzero_branch_cuts_thin_complex

theorem rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AT : TrigOfMultipleArctanTanLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.conditions rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.body F' [((.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.conditions rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.body [(.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.conditions F' rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.result rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.integrals rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) := by linear_combination 2 * hjn
    have q0 := L.fn.sq (c + d * x)
    have hCS := L.pow.ne_zero _ _ hz
    have hC : I.cos (c + d * x) ≠ 0 := left_ne_zero_of_mul hCS
    have hS : I.sin (c + d * x) ≠ 0 := right_ne_zero_of_mul hCS
    have hct : (I.fn .cot (c + d * x))⁻¹ = I.tan (c + d * x) := by rw [L.fn.cot_eq, L.fn.tan_eq, mul_inv, inv_inv, mul_comm]
    have hc0 : I.fn .cot (c + d * x) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero hC (inv_ne_zero hS)
    have hs2 : 1 + I.fn .cot (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.cot_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0 hS
      generalize I.cos (c + d * x) = C at h q0
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    rw [hct]
    have hA := AT.defined _ hC hz2
    have em : I.cos ((2 * (jm : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.cos ((2 * (jm : 𝕜)) * (c + d * x)) := (AT.even _ hC jm).2
    have en : I.cos ((2 * (jn : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.cos ((2 * (jn : 𝕜)) * (c + d * x)) := (AT.even _ hC jn).2
    rw [em, en]
    refine ⟨⟨L.fn.cot_of _ hS, FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ hS) rfl⟩, ⟨⟨⟨⟨hc0, hA⟩, hc0, hA⟩, hF⟩, hs2⟩, ⟨by norm_num, hd⟩, ?_, .inr (.inl ?_)⟩
    · generalize I.fn .cot (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.fn .cot (c + d * x) = T at *
      field_simp at h
      grind

theorem rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.conditions rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.body rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero] at hc' hF
  simp only [rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero]⟩

theorem rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.heads rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero .real := .of_off_all_cuts_real <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => left_ne_zero_of_mul h) rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.heads rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero .complex := .of_off_all_cuts (by decide) <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => left_ne_zero_of_mul h) rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero.heads]) rubi04_07_05Rule002CosPowerSubstitutionWhereSinCosNonzero_branch_cuts_thin_complex

theorem rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AT : TrigOfMultipleArctanTanLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.conditions F' rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.result rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) + 1 := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
    obtain ⟨jp, hjp⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
    obtain rfl : p = ((2 * jp : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
    have q0 := L.fn.sq (c + d * x)
    have hC : I.cos (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0
      generalize I.cos (c + d * x) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    obtain ⟨σ, hσ, hj⟩ := AT.odd _ hC
    have em : I.sin ((2 * (jm : 𝕜) + 1) * I.arctan (I.tan (c + d * x))) = σ * I.sin ((2 * (jm : 𝕜) + 1) * (c + d * x)) := (hj jm).1
    have en : I.sin ((2 * (jn : 𝕜) + 1) * I.arctan (I.tan (c + d * x))) = σ * I.sin ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).1
    rw [em, en]
    have n1 := L.pow.ne_zero _ _ hF
    have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
    rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
    have q1 := L.pow_eq_of_zpow_eq (e := ((2 * jp : ℤ) : 𝕜)) (2 * jp) n1 rfl rfl
    have q2 := L.pow_eq_of_zpow_eq (e := ((2 * jp : ℤ) : 𝕜)) (2 * jp) (mul_ne_zero hσ0 n1) rfl rfl
    have h5 : σ ^ (2 * jp) = 1 := by rw [zpow_mul, zpow_ofNat, hσ, one_zpow]
    rw [q1.2, q2.2, mul_zpow, h5]
    refine ⟨⟨L.fn.tan_of _ hC, FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, q2.1⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (c + d * x) = T at *
      field_simp at h
      grind

theorem rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.body rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero] at hc' hF
  simp only [rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero]⟩

theorem rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero .real := .of_off_all_cuts_real <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero.heads]) rubi04_07_05Rule003SinPowerSubstitutionWhereCosNonzero_branch_cuts_thin_complex

theorem rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AT : TrigOfMultipleArctanTanLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.conditions F' rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.result rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) + 1 := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
    obtain ⟨jp, hjp⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
    obtain rfl : p = ((2 * jp : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
    have q0 := L.fn.sq (c + d * x)
    have hC : I.cos (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0
      generalize I.cos (c + d * x) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    obtain ⟨σ, hσ, hj⟩ := AT.odd _ hC
    have em : I.cos ((2 * (jm : 𝕜) + 1) * I.arctan (I.tan (c + d * x))) = σ * I.cos ((2 * (jm : 𝕜) + 1) * (c + d * x)) := (hj jm).2
    have en : I.cos ((2 * (jn : 𝕜) + 1) * I.arctan (I.tan (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
    rw [em, en]
    have n1 := L.pow.ne_zero _ _ hF
    have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
    rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
    have q1 := L.pow_eq_of_zpow_eq (e := ((2 * jp : ℤ) : 𝕜)) (2 * jp) n1 rfl rfl
    have q2 := L.pow_eq_of_zpow_eq (e := ((2 * jp : ℤ) : 𝕜)) (2 * jp) (mul_ne_zero hσ0 n1) rfl rfl
    have h5 : σ ^ (2 * jp) = 1 := by rw [zpow_mul, zpow_ofNat, hσ, one_zpow]
    rw [q1.2, q2.2, mul_zpow, h5]
    refine ⟨⟨L.fn.tan_of _ hC, FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, q2.1⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (c + d * x) = T at *
      field_simp at h
      grind

theorem rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.body rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero] at hc' hF
  simp only [rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero]⟩

theorem rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero .real := .of_off_all_cuts_real <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero.heads]) rubi04_07_05Rule004CosPowerSubstitutionWhereCosNonzero_branch_cuts_thin_complex

theorem rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AS : TrigOfMultipleArcsinArccosLaws I)
    (hR : ∀ u, I.sin u ≠ 0 → I.rootDefined (1 - I.cos u ^ 2) 2) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.conditions rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.body F' [((.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0)]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.conditions F' rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.result rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.integrals rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (I.sin u) 0 → I.sin u ≠ 0 ∧ I.rootDefined (1 - I.cos u ^ 2) 2 := fun u h =>
    ⟨L.pow.ne_zero _ _ h, hR u (L.pow.ne_zero _ _ h)⟩
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.cos (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arccos _ hr hr0
  rw [show 1 + -1 * I.cos (c + d * x) ^ 2 = 1 - I.cos (c + d * x) ^ 2 by ring, h6]
  have em : I.sin ((jm : 𝕜) * I.fn .arccos (I.cos (c + d * x))) = σ * I.sin ((jm : 𝕜) * (c + d * x)) := hj jm
  have en : I.sin ((jn : 𝕜) * I.fn .arccos (I.cos (c + d * x))) = σ * I.sin ((jn : 𝕜) * (c + d * x)) := hj jn
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, ⟨by norm_num, hd⟩, ?_, .inr (.inl (mul_ne_zero (neg_ne_zero.2 hS) hd))⟩
  field_simp

theorem rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.heads rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  change ExcludedPointsAreIsolatedForAllExponents _ _ "x" rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.conditions rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.body [(.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
    SubstitutionHoldsForAllExponents _ _ "x" rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.conditions (undefinedAtZerosOf rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.body [(.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.result rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.integrals rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero.substs
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero_holds_of_laws L nonzeroDerivativeMapsAreOpen_real (.realWithHeads E) (fun u _ => ?_)
    (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _)⟩
  · slope_values [rubi04_07_05Rule005SinPowerSubstitutionWhereSinNonzero] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize (FieldInterpretation.real.withHeadInterpretation E).sin (env "c" + env "d" * x) = S at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · refine ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), ?_⟩
    change 0 ≤ 1 - Real.cos u ^ 2
    nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.sin u)]

theorem rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AS : TrigOfMultipleArcsinArccosLaws I) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.body F' [((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))), .pow (.int 2) (.int (-1)))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.conditions F' rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.result rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (1 + -1 * I.cos u ^ 2) 2⁻¹ → I.sin u ≠ 0 ∧ I.rootDefined (1 - I.cos u ^ 2) 2 := fun u h => by
    have h1 := L.pow.ne_zero _ _ h
    have h2 := L.root_of_half _ _ 1 h (by norm_num)
    have h3 := L.fn.sq u
    refine ⟨fun h0 => h1 ?_, by rwa [show 1 - I.cos u ^ 2 = 1 + -1 * I.cos u ^ 2 by ring]⟩
    rw [h0] at h3
    linear_combination -h3
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
  obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
  obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.cos (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arccos _ hr hr0
  rw [show 1 + -1 * I.cos (c + d * x) ^ 2 = 1 - I.cos (c + d * x) ^ 2 by ring, h6]
  have em : I.sin ((jm : 𝕜) * I.fn .arccos (I.cos (c + d * x))) = σ * I.sin ((jm : 𝕜) * (c + d * x)) := hj jm
  have en : I.sin ((jn : 𝕜) * I.fn .arccos (I.cos (c + d * x))) = σ * I.sin ((jn : 𝕜) * (c + d * x)) := hj jn
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, ⟨by norm_num, hd⟩, ?_, .inr (.inl (mul_ne_zero (neg_ne_zero.2 hS) hd))⟩
  field_simp

theorem rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.body rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts] at ⊢,
    (((hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).const_mul (c := -1)
      (by norm_num)).const_add 1).congr fun v => by
      slope_values [rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts]⟩

/-- Off the branch cut of the square root, over ℂ. -/
theorem rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts.heads]) rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_05Rule005SinPowerSubstitutionAwayFromBranchCuts]))

theorem rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AS : TrigOfMultipleArcsinArccosLaws I)
    (hR : ∀ u, I.cos u ≠ 0 → I.rootDefined (1 - I.sin u ^ 2) 2) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0)]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.conditions F' rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.result rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (I.cos u) 0 → I.cos u ≠ 0 ∧ I.rootDefined (1 - I.sin u ^ 2) 2 := fun u h =>
    ⟨L.pow.ne_zero _ _ h, hR u (L.pow.ne_zero _ _ h)⟩
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = 2 * (jm : 𝕜) + 1 := by linear_combination 2 * hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.sin (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arcsin _ hr hr0
  rw [show 1 + -1 * I.sin (c + d * x) ^ 2 = 1 - I.sin (c + d * x) ^ 2 by ring, h6]
  have em : I.cos ((2 * (jm : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jm : 𝕜) + 1) * (c + d * x)) := (hj jm).2
  have en : I.cos ((2 * (jn : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, hd, ?_, .inr (.inl (mul_ne_zero hS hd))⟩
  field_simp

theorem rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  change ExcludedPointsAreIsolatedForAllExponents _ _ "x" rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
    SubstitutionHoldsForAllExponents _ _ "x" rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.conditions (undefinedAtZerosOf rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.result rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero.substs
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero_holds_of_laws L nonzeroDerivativeMapsAreOpen_real (.realWithHeads E) (fun u _ => ?_)
    (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _)⟩
  · slope_values [rubi04_07_05Rule006CosPowerSubstitutionWhereCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize (FieldInterpretation.real.withHeadInterpretation E).sin (env "c" + env "d" * x) = S at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · refine ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), ?_⟩
    change 0 ≤ 1 - Real.sin u ^ 2
    nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]

theorem rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AS : TrigOfMultipleArcsinArccosLaws I) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.body F' [((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))), .pow (.int 2) (.int (-1)))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.conditions F' rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.result rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (1 + -1 * I.sin u ^ 2) 2⁻¹ → I.cos u ≠ 0 ∧ I.rootDefined (1 - I.sin u ^ 2) 2 := fun u h => by
    have h1 := L.pow.ne_zero _ _ h
    have h2 := L.root_of_half _ _ 1 h (by norm_num)
    have h3 := L.fn.sq u
    refine ⟨fun h0 => h1 ?_, by rwa [show 1 - I.sin u ^ 2 = 1 + -1 * I.sin u ^ 2 by ring]⟩
    rw [h0] at h3
    linear_combination -h3
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = 2 * (jm : 𝕜) + 1 := by linear_combination 2 * hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.sin (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arcsin _ hr hr0
  rw [show 1 + -1 * I.sin (c + d * x) ^ 2 = 1 - I.sin (c + d * x) ^ 2 by ring, h6]
  have em : I.cos ((2 * (jm : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jm : 𝕜) + 1) * (c + d * x)) := (hj jm).2
  have en : I.cos ((2 * (jn : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, hd, ?_, .inr (.inl (mul_ne_zero hS hd))⟩
  field_simp

theorem rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.body rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts] at ⊢,
    (((hasNonzeroDerivativeNear_sine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).const_mul (c := -1)
      (by norm_num)).const_add 1).congr fun v => by
      slope_values [rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts]⟩

/-- Off the branch cut of the square root, over ℂ. -/
theorem rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts.heads]) rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_05Rule006CosPowerSubstitutionAwayFromBranchCuts]))

theorem rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AT : TrigOfMultipleArctanTanLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.body F' [((.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), .int 0), ((.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.conditions F' rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.result rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (1 * 2⁻¹ * (env "c" + env "d" * x))
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (1 * 2⁻¹ * (env "c" + env "d" * x)) = S at *
    generalize I.cos (1 * 2⁻¹ * (env "c" + env "d" * x)) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
    obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
    obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
    have q0 := L.fn.sq (1 * 2⁻¹ * (c + d * x))
    have hC : I.cos (1 * 2⁻¹ * (c + d * x)) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (1 * 2⁻¹ * (c + d * x)) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (1 * 2⁻¹ * (c + d * x)) = S at h q0
      generalize I.cos (1 * 2⁻¹ * (c + d * x)) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    have em : I.sin (2 * (jm : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.sin ((jm : 𝕜) * (c + d * x)) := (AT.even _ hC jm).1.trans (congrArg _ (by field_simp))
    have en : I.sin (2 * (jn : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.sin ((jn : 𝕜) * (c + d * x)) := (AT.even _ hC jn).1.trans (congrArg _ (by field_simp))
    rw [em, en]
    refine ⟨⟨L.fn.tan_of _ hC, FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, hF⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp at h
      grind

theorem rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.body rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero] at hc' hF
  simp only [rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (1 * 2⁻¹ * env "c")) (b := (1 * 2⁻¹ * env "d")) (by simp_all)).congr fun v => by
      slope_values [rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero]
      rw [mul_add, mul_assoc (1 * 2⁻¹ : ℂ) (env "d") v]⟩

theorem rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero .real := .of_off_all_cuts_real <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.heads rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero.heads]) rubi04_07_05Rule007SinPowerSubstitutionWhereCosNonzero_branch_cuts_thin_complex

theorem rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AT : TrigOfMultipleArctanTanLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.conditions rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.body F' [((.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), .int 0), ((.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.conditions rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.body [(.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.conditions F' rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.result rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.integrals rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (1 * 2⁻¹ * (env "c" + env "d" * x))
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (1 * 2⁻¹ * (env "c" + env "d" * x)) = S at *
    generalize I.cos (1 * 2⁻¹ * (env "c" + env "d" * x)) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
    obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
    obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
    have q0 := L.fn.sq (1 * 2⁻¹ * (c + d * x))
    have hCS := L.pow.ne_zero _ _ hz
    have hC : I.cos (1 * 2⁻¹ * (c + d * x)) ≠ 0 := left_ne_zero_of_mul hCS
    have hS : I.sin (1 * 2⁻¹ * (c + d * x)) ≠ 0 := right_ne_zero_of_mul hCS
    have hct : (I.fn .cot (1 * 2⁻¹ * (c + d * x)))⁻¹ = I.tan (1 * 2⁻¹ * (c + d * x)) := by rw [L.fn.cot_eq, L.fn.tan_eq, mul_inv, inv_inv, mul_comm]
    have hc0 : I.fn .cot (1 * 2⁻¹ * (c + d * x)) ≠ 0 := by rw [L.fn.cot_eq]; exact mul_ne_zero hC (inv_ne_zero hS)
    have hs2 : 1 + I.fn .cot (1 * 2⁻¹ * (c + d * x)) ^ 2 ≠ 0 := by
      rw [L.fn.cot_eq]
      intro h
      generalize I.sin (1 * 2⁻¹ * (c + d * x)) = S at h q0 hS
      generalize I.cos (1 * 2⁻¹ * (c + d * x)) = C at h q0
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    rw [hct]
    have hA := AT.defined _ hC hz2
    have em : I.cos (2 * (jm : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.cos ((jm : 𝕜) * (c + d * x)) := (AT.even _ hC jm).2.trans (congrArg _ (by field_simp))
    have en : I.cos (2 * (jn : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.cos ((jn : 𝕜) * (c + d * x)) := (AT.even _ hC jn).2.trans (congrArg _ (by field_simp))
    rw [em, en]
    refine ⟨⟨L.fn.cot_of _ hS, FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ hS) rfl⟩, ⟨⟨⟨⟨hc0, hA⟩, hc0, hA⟩, hF⟩, hs2⟩, ⟨by norm_num, hd⟩, ?_, .inr (.inl ?_)⟩
    · generalize I.fn .cot (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.fn .cot (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp at h
      grind

theorem rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.conditions rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.body rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero] at hc' hF
  simp only [rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (1 * 2⁻¹ * env "c")) (b := (1 * 2⁻¹ * env "d")) (by simp_all)).congr fun v => by
      slope_values [rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero]
      rw [mul_add, mul_assoc (1 * 2⁻¹ : ℂ) (env "d") v]⟩

theorem rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.heads rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero .real := .of_off_all_cuts_real <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => left_ne_zero_of_mul h) rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.heads rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero .complex := .of_off_all_cuts (by decide) <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => left_ne_zero_of_mul h) rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero.heads]) rubi04_07_05Rule008CosPowerSubstitutionWhereSinCosNonzero_branch_cuts_thin_complex

theorem rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AT : TrigOfMultipleArctanTanLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0), ((.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions F' rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.result rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (env "c" + env "d" * x) = S at *
    generalize I.cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
    obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n * 2⁻¹ = ↑j := by assumption
    obtain rfl : n = 2 * (jn : 𝕜) := by linear_combination 2 * hjn
    have q0 := L.fn.sq (c + d * x)
    have hC : I.cos (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (c + d * x) = S at h q0
      generalize I.cos (c + d * x) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    have em : I.sin ((2 * (jm : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.sin ((2 * (jm : 𝕜)) * (c + d * x)) := (AT.even _ hC jm).1
    have en : I.cos ((2 * (jn : 𝕜)) * I.arctan (I.tan (c + d * x))) = I.cos ((2 * (jn : 𝕜)) * (c + d * x)) := (AT.even _ hC jn).2
    rw [em, en]
    refine ⟨⟨L.fn.tan_of _ hC, FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, hF⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (c + d * x) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (c + d * x) = T at *
      field_simp at h
      grind

theorem rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at hc' hF
  simp only [rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).congr fun v => by
      slope_values [rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero]⟩

theorem rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero .real := .of_off_all_cuts_real <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads]) rubi04_07_05Rule009PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_branch_cuts_thin_complex

theorem rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AS : TrigOfMultipleArcsinArccosLaws I)
    (hR : ∀ u, I.cos u ≠ 0 → I.rootDefined (1 - I.sin u ^ 2) 2) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body F' [((.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))), .int 0)]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions F' rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.result rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (I.cos u) 0 → I.cos u ≠ 0 ∧ I.rootDefined (1 - I.sin u ^ 2) 2 := fun u h =>
    ⟨L.pow.ne_zero _ _ h, hR u (L.pow.ne_zero _ _ h)⟩
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.sin (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arcsin _ hr hr0
  rw [show 1 + -1 * I.sin (c + d * x) ^ 2 = 1 - I.sin (c + d * x) ^ 2 by ring, h6]
  have em : I.sin ((2 * (jm : 𝕜)) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.sin ((2 * (jm : 𝕜)) * (c + d * x)) := (hj jm).1
  have en : I.cos ((2 * (jn : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, hd, ?_, .inr (.inl (mul_ne_zero hS hd))⟩
  field_simp

theorem rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  change ExcludedPointsAreIsolatedForAllExponents _ _ "x" rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))] ∧
    SubstitutionHoldsForAllExponents _ _ "x" rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions (undefinedAtZerosOf rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.result rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.substs
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_holds_of_laws L nonzeroDerivativeMapsAreOpen_real (.realWithHeads E) (fun u _ => ?_)
    (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _)⟩
  · slope_values [rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (env "c" + env "d" * x)
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize (FieldInterpretation.real.withHeadInterpretation E).sin (env "c" + env "d" * x) = S at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (env "c" + env "d" * x) = C at *
    generalize env "d" = d at *
    grind
  · refine ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), ?_⟩
    change 0 ≤ 1 - Real.sin u ^ 2
    nlinarith [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]

theorem rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AS : TrigOfMultipleArcsinArccosLaws I) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.conditions rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.body F' [((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))), .pow (.int 2) (.int (-1)))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.conditions F' rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.result rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.integrals rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  have hR : ∀ u, P.powDefined (1 + -1 * I.sin u ^ 2) 2⁻¹ → I.cos u ≠ 0 ∧ I.rootDefined (1 - I.sin u ^ 2) 2 := fun u h => by
    have h1 := L.pow.ne_zero _ _ h
    have h2 := L.root_of_half _ _ 1 h (by norm_num)
    have h3 := L.fn.sq u
    refine ⟨fun h0 => h1 ?_, by rwa [show 1 - I.sin u ^ 2 = 1 + -1 * I.sin u ^ 2 by ring]⟩
    rw [h0] at h3
    linear_combination -h3
  clear hN
  casesm* _ ∧ _
  have hd : d ≠ 0 := by assumption
  obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = 2 * (jm : 𝕜) := by linear_combination 2 * hjm
  obtain ⟨jn, hjn⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = 2 * (jn : 𝕜) + 1 := by linear_combination 2 * hjn
  obtain ⟨jp, hjp⟩ : ∃ j : ℤ, (p + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = ((2 * jp + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hjp
  have q0 := L.fn.sq (c + d * x)
  obtain ⟨hS, hr⟩ := hR _ hz
  have hr0 : 1 - I.sin (c + d * x) ^ 2 ≠ 0 := fun h => hS (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination q0 + h))
  obtain ⟨hA, σ, hσ, h6, hj⟩ := AS.arcsin _ hr hr0
  rw [show 1 + -1 * I.sin (c + d * x) ^ 2 = 1 - I.sin (c + d * x) ^ 2 by ring, h6]
  have em : I.sin ((2 * (jm : 𝕜)) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.sin ((2 * (jm : 𝕜)) * (c + d * x)) := (hj jm).1
  have en : I.cos ((2 * (jn : 𝕜) + 1) * I.fn .arcsin (I.sin (c + d * x))) = σ * I.cos ((2 * (jn : 𝕜) + 1) * (c + d * x)) := (hj jn).2
  rw [em, en]
  have n1 := L.pow.ne_zero _ _ hF
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  rw [show ∀ A B : 𝕜, a * (σ * A) + b * (σ * B) = σ * (a * A + b * B) from fun _ _ => by ring]
  have q1 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) n1 rfl rfl
  have q2 := L.pow_eq_of_zpow_eq (e := ((2 * jp + 1 : ℤ) : 𝕜)) (2 * jp + 1) (mul_ne_zero hσ0 n1) rfl rfl
  have h5 : σ ^ (2 * jp + 1) = σ := by rw [zpow_add₀ hσ0, zpow_mul, zpow_ofNat, hσ, one_zpow, one_mul, zpow_one]
  rw [q1.2, q2.2, mul_zpow, h5]
  refine ⟨⟨⟨⟨hA, hA⟩, q2.1⟩, hr, mul_ne_zero hσ0 hS⟩, hd, ?_, .inr (.inl (mul_ne_zero hS hd))⟩
  field_simp

theorem rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.conditions rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.body rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts] at ⊢,
    (((hasNonzeroDerivativeNear_sine_square (E := E) (t := t) (a := env "c") (b := env "d") (by simp_all)).const_mul (c := -1)
      (by norm_num)).const_add 1).congr fun v => by
      slope_values [rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts]⟩

/-- Off the branch cut of the square root, over ℂ. -/
theorem rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.heads rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts.heads]) rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_05Rule010PowerOfLinearInSinAndCosSubstitutionAwayFromBranchCuts]))

theorem rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (AT : TrigOfMultipleArctanTanLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body F' [((.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), .int 0), ((.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)), .pow (.int 2) (.int (-1)))]) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body [(.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))] ∧
      SubstitutionHoldsForAllExponents I P "x" rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions F' rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.result rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.integrals rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.substs := by
  refine ⟨L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_, L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at hc hF ⊢
    have q0 := L.fn.sq (1 * 2⁻¹ * (env "c" + env "d" * x))
    have hd : env "d" ≠ 0 := by casesm* _ ∧ _; assumption
    clear hc hF
    generalize I.sin (1 * 2⁻¹ * (env "c" + env "d" * x)) = S at *
    generalize I.cos (1 * 2⁻¹ * (env "c" + env "d" * x)) = C at *
    generalize env "d" = d at *
    grind
  · have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hz
    slope_values [rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
    clear hN
    obtain ⟨hz, hz2⟩ := hz
    casesm* _ ∧ _
    have hd : d ≠ 0 := by assumption
    obtain ⟨jm, hjm⟩ : ∃ j : ℤ, m = ↑j := by assumption
    obtain rfl : m = (jm : 𝕜) := by linear_combination hjm
    obtain ⟨jn, hjn⟩ : ∃ j : ℤ, n = ↑j := by assumption
    obtain rfl : n = (jn : 𝕜) := by linear_combination hjn
    have q0 := L.fn.sq (1 * 2⁻¹ * (c + d * x))
    have hC : I.cos (1 * 2⁻¹ * (c + d * x)) ≠ 0 := L.pow.ne_zero _ _ hz
    have hs2 : 1 + I.tan (1 * 2⁻¹ * (c + d * x)) ^ 2 ≠ 0 := by
      rw [L.fn.tan_eq]
      intro h
      generalize I.sin (1 * 2⁻¹ * (c + d * x)) = S at h q0
      generalize I.cos (1 * 2⁻¹ * (c + d * x)) = C at h q0 hC
      field_simp at h
      exact one_ne_zero (α := 𝕜) (by linear_combination h - q0)
    have hA := AT.defined _ hC hz2
    have em : I.sin (2 * (jm : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.sin ((jm : 𝕜) * (c + d * x)) := (AT.even _ hC jm).1.trans (congrArg _ (by field_simp))
    have en : I.cos (2 * (jn : 𝕜) * I.arctan (I.tan (1 * 2⁻¹ * (c + d * x)))) = I.cos ((jn : 𝕜) * (c + d * x)) := (AT.even _ hC jn).2.trans (congrArg _ (by field_simp))
    rw [em, en]
    refine ⟨⟨L.fn.tan_of _ hC, FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ hC) rfl⟩, ⟨⟨⟨hA, hA⟩, hF⟩, hs2⟩, hd, ?_, .inr (.inl ?_)⟩
    · generalize I.tan (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp
    · intro h
      apply hs2
      generalize I.tan (1 * 2⁻¹ * (c + d * x)) = T at *
      field_simp at h
      grind

theorem rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.conditions rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.body rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at hc' hF
  simp only [rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero] at ⊢,
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (1 * 2⁻¹ * env "c")) (b := (1 * 2⁻¹ * env "d")) (by simp_all)).congr fun v => by
      slope_values [rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero]
      rw [mul_add, mul_assoc (1 * 2⁻¹ : ℂ) (env "d") v]⟩

theorem rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero .real := .of_off_all_cuts_real <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_excluded_points_isolated).1 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads]) rfl

/-- Over ℂ, off the branch cuts of the inverse tangent. -/
theorem rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  (holdsOffAllCutsWithHeads_of_tangent_substitution ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ h => h) rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_excluded_points_isolated).2 (by simp [AllHeadsHaveMeaning, rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero.heads]) rubi04_07_05Rule011PowerOfLinearInSinAndCosSubstitutionWhereCosNonzero_branch_cuts_thin_complex

end OSR.Rubi
