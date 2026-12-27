module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfAngleSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ), Toolkit.RuleAppliesAt .real rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env,0,?_,Eventually.of_forall fun v => ?_⟩ <;>
    norm_num [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.real]

theorem rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_applies_somewhere_complex : ∃ (env : String → ℂ) (t : ℂ), Toolkit.RuleAppliesAt .complex rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion env t := by
  let env : String → ℂ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env,0,?_,Eventually.of_forall fun v => ?_⟩ <;>
    norm_num [rubi04_03_03_01Rule027PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.complex]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.10 #22: rewriting as the same integral. -/
theorem rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.conditions
      rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.body rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.result
      rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hplus : ∀ u : 𝕜, 2 * I.sin (u * 2⁻¹ + I.pi * 4⁻¹) ^ 2 = 1 + I.sin u)
    (hminus : ∀ u : 𝕜, 2 * I.sin (u * 2⁻¹ - I.pi * 4⁻¹) ^ 2 = 1 - I.sin u) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.result
      rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, ← sub_eq_add_neg] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "n" = n at *
  rcases hc with ⟨hab, ⟨k, rfl⟩, _, _, _, _, ha, hb, _, _⟩
  have heq : a + b * I.sin (e + f * x) =
      (2 * a) * I.sin (2⁻¹ * (e + I.pi * a * (2 * b)⁻¹) + f * x * 2⁻¹) ^ 2 := by
    have h : (a - b) * (a + b) = 0 := by linear_combination hab
    rcases mul_eq_zero.mp h with h | h
    · have h := sub_eq_zero.mp h
      subst b
      rw [show 2⁻¹ * (e + I.pi * a * (2 * a)⁻¹) + f * x * 2⁻¹ =
          (e + f * x) * 2⁻¹ + I.pi * 4⁻¹ by field_simp; ring]
      linear_combination -a * hplus (e + f * x)
    · have h : b = -a := by linear_combination h
      subst b
      rw [show 2⁻¹ * (e + I.pi * a * (2 * -a)⁻¹) + f * x * 2⁻¹ =
          (e + f * x) * 2⁻¹ - I.pi * 4⁻¹ by field_simp; ring]
      linear_combination -a * hminus (e + f * x)
  rw [heq] at hF ⊢
  generalize I.sin (2⁻¹ * (e + I.pi * a * (2 * b)⁻¹) + f * x * 2⁻¹) = S at *
  have hS : S ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2 (by simp [h])
  refine ⟨⟨hF.1, hb, (L.powDefined_two_mul_int_iff_ne_zero k).2 hS⟩,
    L.pow.int_defined _ _ (mul_ne_zero (by norm_num) ha), ?_⟩
  have hk : (2 : 𝕜) * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; rfl
  simp only [hk, L.pow.pow_int, mul_zpow, zpow_mul, zpow_ofNat]
  ring

private theorem half_angle_square_real (u : ℝ) : 2 * Real.sin (u * 2⁻¹ + Real.pi * 4⁻¹) ^ 2 = 1 + Real.sin u := by
  have h := halfAnglePlusQuarterPiLaws_real (E := HeadInterpretation.none) |>.sin u
  have hc := Real.sin_sq_add_cos_sq (u * 2⁻¹ + Real.pi * 4⁻¹)
  change Real.sin u = Real.sin (u * 2⁻¹ + Real.pi * 4⁻¹) ^ 2 -
    Real.cos (u * 2⁻¹ + Real.pi * 4⁻¹) ^ 2 at h
  linear_combination hc - h

private theorem half_angle_square_complex (u : ℂ) : 2 * Complex.sin (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) ^ 2 = 1 + Complex.sin u := by
  have h := halfAnglePlusQuarterPiLaws_complex (E := HeadInterpretation.none) |>.sin u
  have hc := Complex.sin_sq_add_cos_sq (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹)
  change Complex.sin u = Complex.sin (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) ^ 2 -
    Complex.cos (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) ^ 2 at h
  linear_combination hc - h

theorem rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real half_angle_square_real (fun u => by
    have h := half_angle_square_real (-u)
    rw [Real.sin_neg, show -u * 2⁻¹ + Real.pi * 4⁻¹ = -(u * 2⁻¹ - Real.pi * 4⁻¹) by ring,
      Real.sin_neg, neg_sq] at h
    exact h)

theorem rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex half_angle_square_complex (fun u => by
    have h := half_angle_square_complex (-u)
    rw [Complex.sin_neg, show -u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹ = -(u * 2⁻¹ - (Real.pi : ℂ) * 4⁻¹) by ring,
      Complex.sin_neg, neg_sq] at h
    exact h)

end OSR.Rubi
