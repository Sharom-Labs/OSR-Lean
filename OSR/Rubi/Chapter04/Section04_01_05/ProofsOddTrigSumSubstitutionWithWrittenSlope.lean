module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.SubstitutionDomain
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Substituting the perpendicular trigonometric sum

If `B = a cos z + b sin z` and `Y = b cos z - a sin z`, then
`a² + b² - Y² = B²` even for an isotropic amplitude over ℂ. The
odd exponent splits off the single factor of `B` in the derivative of `Y`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the written perpendicular sum whenever the phase slope is nonzero. -/
def rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope : CalculusRule := { rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution with
  id := "integration.rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:2"
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)] }

theorem rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.conditions rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.body rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.result
      rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.integrals rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope] at hc ⊢
  change TermIsDefined I P (Function.update env "x" x) rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution.body at hF
  slope_values [rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution] at hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  set C := I.cos (c + d * x)
  set S := I.sin (c + d * x)
  set B := a * C + b * S
  set R := a ^ 2 + b ^ 2 + -1 * (b * C + -1 * a * S) ^ 2
  have hs := L.fn.sq (c + d * x)
  have hR : R = B ^ 2 := by
    dsimp only [R, B]
    linear_combination -(a ^ 2 + b ^ 2) * hs
  have hd : d ≠ 0 := by assumption
  have hB : B ≠ 0 := L.pow.ne_zero _ _ (by assumption : P.powDefined B (2 * ↑j0 + 1))
  have hK : (2 * (j0 : 𝕜) + 1) = ((2 * j0 + 1 : ℤ) : 𝕜) := by push_cast; ring
  have hU : (2 * (j0 : 𝕜) + 1 + -1) * 2⁻¹ = (j0 : 𝕜) := by field_simp; ring
  have hP : P.powDefined R ((2 * (j0 : 𝕜) + 1 + -1) * 2⁻¹) := by
    rw [hU, hR]
    exact L.pow.int_defined _ _ (pow_ne_zero _ hB)
  refine ⟨hP, ⟨neg_ne_zero.mpr one_ne_zero, hd⟩, ?_, .inl (L.alg.ne_zero _ _ (by assumption))⟩
  rw [hU, hK, hR, L.pow.pow_int, L.pow.pow_int, ← zpow_natCast B 2, ← zpow_mul, zpow_add₀ hB]
  rw [show ((2 : ℕ) : ℤ) * j0 = 2 * j0 by rfl, zpow_one]
  dsimp only [B]
  field_simp
  ring_nf


theorem rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope .real := rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

/-- With `a = 1`, `b = 0`, and `n = 1` the source is nonzero at phase `1`.
This point is outside the original guard, both because `b = 0` and because
`(n - 1) / 2` is not positive. -/
theorem rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_instance_real :
    let r := rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope, rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hs, hc, hs.ne', hc.ne']

/-- The same point is in the complex power domain: the base is positive real,
and the residual exponent is zero. -/
theorem rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_instance_complex :
    let r := rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope
    let env : String → ℂ := fun s => if s = "b" then 0 else if s = "m" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hsc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hcc : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitutionWithWrittenSlope, rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc]

end OSR.Rubi
