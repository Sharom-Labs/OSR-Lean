module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Remove the affine trigonometric binomial by a real phase rotation -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem phase_factor {a b z p : ℝ} (ha : a ≠ 0)
    (H : RealPowerIsDefined (a * Real.cos z + b * Real.sin z) p) :
    let r := |a| * √(1 + (b * a⁻¹) ^ 2)
    let v := a * |a|⁻¹ * Real.cos (z - Real.arctan (b * a⁻¹))
    RealPowerIsDefined r p ∧ RealPowerIsDefined v p ∧
      r ^ p * v ^ p = (a * Real.cos z + b * Real.sin z) ^ p := by
  dsimp only
  have hs : 0 < √(1 + (b * a⁻¹) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have habs : 0 < |a| := abs_pos.mpr ha
  have hr := mul_pos habs hs
  have he : (|a| * √(1 + (b * a⁻¹) ^ 2)) * (a * |a|⁻¹ * Real.cos (z - Real.arctan (b * a⁻¹))) =
      a * Real.cos z + b * Real.sin z := by
    rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
    field_simp [ha, habs.ne', hs.ne']
  rw [← he] at H
  refine ⟨Or.inl hr, ?_, ?_⟩
  · rcases H with h | ⟨h, k, hk⟩
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨(mul_ne_zero_iff.mp h).2, k, hk⟩
  · rw [← he]
    rcases H with h | ⟨_, k, rfl⟩
    · exact (Real.mul_rpow hr.le (pos_of_mul_pos_right h hr.le).le).symm
    · simp only [Real.rpow_intCast, mul_zpow]

namespace Section04_01_05

def phaseAngle : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))

def phaseRatio : Expr := .app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))

def phaseAbs : Expr := .app1 .abs (.var "a")

def phaseAmplitude : Expr := .app2 .mul phaseAbs
  (.app2 .root (.app2 .add (.int 1) (.pow phaseRatio (.int 2))) (.int 2))

def phaseWave : Expr := .app2 .mul (.app2 .mul (.var "a") (.pow phaseAbs (.int (-1))))
  (.app1 .cos (.app2 .sub phaseAngle (.app1 .arctan phaseRatio)))

end Section04_01_05

open Section04_01_05

/-- Rotate the binomial to a single trigonometric power, retaining the sign of `a`. -/
def rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase : CalculusRule :=
  { rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase"
    conditions := [.ne (.var "a") (.int 0)]
    result := .app2 .mul (.pow phaseAmplitude (.var "n")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app1 .sin phaseAngle) (.var "m")) (.pow phaseWave (.var "n")))]
    description := "Real phase rotation of the affine trigonometric binomial" }

def rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads : List HeadSemantics := []

theorem rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase_holds_real :
    rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.HoldsForAllExponentsWithHeads rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase, rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting] at hc hF ⊢
  simp only [phaseAmplitude, phaseWave, phaseAbs, phaseRatio, phaseAngle] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    zpow_neg, zpow_one] at hc hF ⊢
  obtain ⟨hr, hv, he⟩ := phase_factor hc hF.2
  refine ⟨⟨hF.1, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨trivial, abs_ne_zero.mpr hc⟩, hc, trivial⟩, hv⟩
  · simp only [assignmentWithIntegrals, String.reduceEq, ite_false, intValue_real_two, abs_eq_zero, hc, not_false_eq_true, true_and]
    exact ⟨by positivity, hr⟩
  · simp [assignmentWithIntegrals, exprValue, evalWithPowers, Function.update, realWithHeads_pow,
      Real.rpow_two, Real.rpow_neg_one]
    rw [mul_left_comm, he]

private theorem phase_instance_021 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "c" ∨ s = "x" then Real.pi / 12 else 1
    let r := rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase, rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting, List.mem_singleton, forall_eq]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    zpow_neg, zpow_one]
  have hsin : 0 < Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
  have hcos : 0 < Real.cos (Real.pi / 6) := by rw [Real.cos_pi_div_six]; positivity
  have hangle : Real.pi / 12 + Real.pi / 12 = Real.pi / 6 := by ring
  have hsum : 0 < Real.cos (Real.pi / 6) + Real.sin (Real.pi / 6) := add_pos hcos hsin
  simp only [one_mul, one_ne_zero, not_false_eq_true, hangle, RealPowerIsDefined, hsin, hcos, hsum, true_or, true_and]

/-- Rotate the binomial to a single trigonometric power, retaining the sign of `a`. -/
def rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase : CalculusRule :=
  { rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase"
    conditions := [.ne (.var "a") (.int 0)]
    result := .app2 .mul (.pow phaseAmplitude (.var "n")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app1 .cos phaseAngle) (.var "m")) (.pow phaseWave (.var "n")))]
    description := "Real phase rotation of the affine trigonometric binomial" }

def rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads : List HeadSemantics := []

theorem rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase_holds_real :
    rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.HoldsForAllExponentsWithHeads rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase, rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting] at hc hF ⊢
  simp only [phaseAmplitude, phaseWave, phaseAbs, phaseRatio, phaseAngle] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    zpow_neg, zpow_one] at hc hF ⊢
  obtain ⟨hr, hv, he⟩ := phase_factor hc hF.2
  refine ⟨⟨hF.1, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨trivial, abs_ne_zero.mpr hc⟩, hc, trivial⟩, hv⟩
  · simp only [assignmentWithIntegrals, String.reduceEq, ite_false, intValue_real_two, abs_eq_zero, hc, not_false_eq_true, true_and]
    exact ⟨by positivity, hr⟩
  · simp [assignmentWithIntegrals, exprValue, evalWithPowers, Function.update, realWithHeads_pow,
      Real.rpow_two, Real.rpow_neg_one]
    rw [mul_left_comm, he]

private theorem phase_instance_022 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "c" ∨ s = "x" then Real.pi / 12 else 1
    let r := rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase, rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting, List.mem_singleton, forall_eq]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    zpow_neg, zpow_one]
  have hsin : 0 < Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
  have hcos : 0 < Real.cos (Real.pi / 6) := by rw [Real.cos_pi_div_six]; positivity
  have hangle : Real.pi / 12 + Real.pi / 12 = Real.pi / 6 := by ring
  have hsum : 0 < Real.cos (Real.pi / 6) + Real.sin (Real.pi / 6) := add_pos hcos hsin
  simp only [one_mul, one_ne_zero, not_false_eq_true, hangle, RealPowerIsDefined, hsin, hcos, hsum, true_or, true_and]

/-- Rotate the binomial to a single trigonometric power, retaining the sign of `a`. -/
def rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase : CalculusRule :=
  { rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase"
    conditions := [.ne (.var "a") (.int 0)]
    result := .app2 .mul (.pow phaseAmplitude (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app1 .cos phaseAngle) (.var "m")) (.pow (.app1 .sin phaseAngle) (.var "n"))) (.pow phaseWave (.var "p")))]
    description := "Real phase rotation of the affine trigonometric binomial" }

def rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads : List HeadSemantics := []

theorem rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase_holds_real :
    rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.HoldsForAllExponentsWithHeads rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase, rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting] at hc hF ⊢
  simp only [phaseAmplitude, phaseWave, phaseAbs, phaseRatio, phaseAngle] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    zpow_neg, zpow_one] at hc hF ⊢
  obtain ⟨hr, hv, he⟩ := phase_factor hc hF.2
  refine ⟨⟨hF.1, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨⟨trivial, abs_ne_zero.mpr hc⟩, hc, trivial⟩, hv⟩
  · simp only [assignmentWithIntegrals, String.reduceEq, ite_false, intValue_real_two, abs_eq_zero, hc, not_false_eq_true, true_and]
    exact ⟨by positivity, hr⟩
  · simp [assignmentWithIntegrals, exprValue, evalWithPowers, Function.update, realWithHeads_pow,
      Real.rpow_two, Real.rpow_neg_one]
    rw [mul_left_comm, he]

private theorem phase_instance_040 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "c" ∨ s = "x" then Real.pi / 12 else 1
    let r := rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingRealPhase, rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting, List.mem_singleton, forall_eq]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    zpow_neg, zpow_one]
  have hsin : 0 < Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]; norm_num
  have hcos : 0 < Real.cos (Real.pi / 6) := by rw [Real.cos_pi_div_six]; positivity
  have hangle : Real.pi / 12 + Real.pi / 12 = Real.pi / 6 := by ring
  have hsum : 0 < Real.cos (Real.pi / 6) + Real.sin (Real.pi / 6) := add_pos hcos hsin
  simp only [one_mul, one_ne_zero, not_false_eq_true, hangle, RealPowerIsDefined, hsin, hcos, hsum, true_or, true_and]

end OSR.Rubi
