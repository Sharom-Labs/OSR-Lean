module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus

/-- `rubi1213r62` with the condition `c ≠ 0`. -/
def rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction with
    id := rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .rat (.var "m"),
    .nint (.var "m"),
    .gt (.var "m") (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.3 #62: lowering `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.body
        rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate, rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, -, ho1, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction_holds_complex : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction, rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction_holds_real : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction, rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_real.off_all_cuts_real
