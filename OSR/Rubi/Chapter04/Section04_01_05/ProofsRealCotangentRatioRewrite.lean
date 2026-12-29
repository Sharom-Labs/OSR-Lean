module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRealRationalRatioSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # The balanced cotangent rewrite on the real source power domains -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewritingRealRatio : CalculusRule :=
  { rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewritingRealRatio"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:15"
    conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewritingRealRatio_holds_real :
    rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewritingRealRatio.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewritingRealRatio,
    rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, ite_true]
  read_rule
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [FieldInterpretation.real, PowerExtension.real] at hc hF ⊢
  obtain rfl : m = -n := by linear_combination hc
  obtain ⟨hs, hu⟩ := hF
  have hs0 := RealPowerIsDefined.ne_zero hs
  let z := c + d * x
  have he : (a * Real.cos z + b * Real.sin z) / Real.sin z = b + a * (Real.cos z * (Real.sin z)⁻¹) := by
    field_simp [show Real.sin z ≠ 0 from hs0]
    ring
  obtain ⟨hd, hr⟩ := RealRationalTrigRatio.ratio_power hu hs
  rw [he] at hd hr
  simp only [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  exact ⟨⟨hs0, hd⟩, hr⟩

theorem rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewritingRealRatio_instance_real :
    let r := rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewritingRealRatio
    let env : String → ℝ := fun s =>
      if s = "c" then Real.pi / 4 else if s = "d" then 0 else
      if s = "m" then -(1 / 2) else if s = "n" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewritingRealRatio,
    rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, pow_defined_iff_real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  constructor <;> left <;> positivity

end OSR.Rubi
