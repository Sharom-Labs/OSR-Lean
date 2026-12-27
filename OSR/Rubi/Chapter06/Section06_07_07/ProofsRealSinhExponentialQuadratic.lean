module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # The real exponential quadratic in an affine sinh power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem positive_scale {v u n : ℝ} (hu : 0 < u) (h : RealPowerIsDefined (v * u) n) :
    RealPowerIsDefined v n ∧ (v * u) ^ n = v ^ n * u ^ n := by
  rcases h with hp | ⟨hn, k, rfl⟩
  · have hv := pos_of_mul_pos_left hp hu.le
    exact ⟨Or.inl hv, Real.mul_rpow hv.le hu.le⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul hn, k, rfl⟩, by simp only [Real.rpow_intCast, mul_zpow]⟩

private theorem exponential_quadratic (f g z : ℝ) :
    f + g * Real.sinh z = (g * Real.exp z ^ 2 + 2 * f * Real.exp z - g) * (2 * Real.exp z)⁻¹ := by
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp [Real.exp_ne_zero z]
  ring

private theorem exponential_cosh (z : ℝ) :
    Real.cosh z = (1 + Real.exp z ^ 2) * (2 * Real.exp z)⁻¹ := by
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp [Real.exp_ne_zero z]
  ring

private theorem split_sinh_power {f g z n : ℝ} (h : RealPowerIsDefined (f + g * Real.sinh z) n) :
    RealPowerIsDefined (g * Real.exp z ^ 2 + 2 * f * Real.exp z - g) n ∧
      (g * Real.exp z ^ 2 + 2 * f * Real.exp z - g) ^ n * ((2 * Real.exp z)⁻¹) ^ n =
        (f + g * Real.sinh z) ^ n := by
  rw [exponential_quadratic] at h ⊢
  obtain ⟨hd, heq⟩ := positive_scale (inv_pos.mpr (mul_pos two_pos (Real.exp_pos z))) h
  exact ⟨hd, heq.symm⟩

private theorem real_ratio_power {v u n : ℝ} (hu : 0 < u) (h : RealPowerIsDefined v n) :
    RealPowerIsDefined (v * u⁻¹) n ∧ (v * u⁻¹) ^ n = u ^ (-n) * v ^ n := by
  have hd : RealPowerIsDefined (v * u⁻¹) n := h.imp (fun hv => mul_pos hv (inv_pos.mpr hu))
    fun hv => ⟨mul_ne_zero hv.1 (inv_ne_zero hu.ne'), hv.2⟩
  refine ⟨hd, ?_⟩
  rw [(positive_scale (inv_pos.mpr hu) hd).2, Real.inv_rpow hu.le, Real.rpow_neg hu.le, mul_comm]

namespace RealSinhExponential

def z : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
def u : Expr := .app1 .exp z
def quadratic : Expr := .app2 .add
  (.app2 .add (.app2 .mul (.var "g") (.pow u (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) u))
  (.app2 .mul (.int (-1)) (.var "g"))
def weight : Expr := .pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))
def denominator : Expr := .app2 .mul (.int 2) u
def ratioDenominator : Expr := .app2 .add (.int 1) (.pow u (.int 2))
def expResult (r : CalculusRule) : CalculusRule :=
  { r with
    conditions := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul weight (.app2 .mul (.pow quadratic (.var "n"))
      (.pow (.pow denominator (.int (-1))) (.var "n"))))]
    offCutComplex := []
    description := "Replace the affine sinh power by a real exponential quadratic" }

end RealSinhExponential

open RealSinhExponential

open Lean.Parser.Tactic in
local macro "read_sinh_exp" loc:(location)? : tactic =>
  `(tactic| simp [expResult, RealSinhExponential.quadratic, RealSinhExponential.z, RealSinhExponential.u,
    weight, denominator, ratioDenominator, ConditionHolds, AllConditionsHold, TermIsDefined, AllIntegrandsDefined,
    ConditionHoldsWithPowers, assignmentWithIntegrals, exprValue, evalWithPowers, DefinedWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one,
    sub_eq_add_neg] $[$loc]?)

/-- Use the real exponential quadratic without imposing a vanishing sum of squares. -/
def rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic : CalculusRule :=
  { expResult rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting with
    id := "integration.rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic" }

def rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads : List HeadSemantics := []

theorem rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic_holds_real :
    rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.HoldsForAllExponentsWithHeads rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic, expResult, rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting] at hc hF ⊢
  read_sinh_exp at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, (env "d" + env "e" * x) = z at *
  obtain ⟨hd, heq⟩ := split_sinh_power hF.2
  exact ⟨⟨hF.1, by simpa only [sub_eq_add_neg] using hd, Or.inl (by positivity)⟩,
    Or.inl (by simpa only [sub_eq_add_neg, mul_inv_rev] using heq)⟩

/-- Use the real exponential quadratic without imposing a vanishing sum of squares. -/
def rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic : CalculusRule :=
  { expResult rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting with
    id := "integration.rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic" }

def rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads : List HeadSemantics := []

theorem rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic_holds_real :
    rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.HoldsForAllExponentsWithHeads rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic, expResult, rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting] at hc hF ⊢
  read_sinh_exp at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, (env "d" + env "e" * x) = z at *
  obtain ⟨hd, heq⟩ := split_sinh_power hF.2
  exact ⟨⟨hF.1, by simpa only [sub_eq_add_neg] using hd, Or.inl (by positivity)⟩,
    Or.inl (by simpa only [sub_eq_add_neg, mul_inv_rev] using heq)⟩

/-- Use the real exponential quadratic without imposing a vanishing sum of squares. -/
def rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic : CalculusRule :=
  { rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting with
    id := "integration.rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic"
    conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0)]
    result := .var "I1"
    integrals := [("I1", .app2 .mul weight (.pow (.app2 .mul quadratic (.pow ratioDenominator (.int (-1)))) (.var "n")))]
    description := "Combine opposite powers using the real exponential quotient" }

def rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads : List HeadSemantics := []

theorem rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic_holds_real :
    rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.HoldsForAllExponentsWithHeads rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic, expResult, rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting] at hc hF ⊢
  read_sinh_exp at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, (env "d" + env "e" * x) = z at *
  have hC := Real.cosh_pos z
  obtain ⟨hd, heq⟩ := real_ratio_power hC hF.2
  have hD : 0 < 1 + Real.exp z ^ 2 := by positivity
  have hEq : (f + g * Real.sinh z) * (Real.cosh z)⁻¹ =
      (g * Real.exp z ^ 2 + 2 * f * Real.exp z - g) * (1 + Real.exp z ^ 2)⁻¹ := by
    rw [exponential_quadratic, exponential_cosh]
    field_simp [(Real.exp_pos z).ne', hD.ne']
  rw [hEq, sub_eq_add_neg] at hd heq
  rw [show env "m" = -n by linarith]
  exact ⟨⟨hF.1.1, hD.ne', hd⟩, by rw [heq, mul_assoc]⟩

private def instanceEnv (s : String) : ℝ :=
  if s = "d" then -1 else if s = "F" then 2 else if s = "n" then 1 / 2
  else if s = "m" then -1 / 2 else 1

private theorem real_instance_25 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P instanceEnv c) ∧
      DefinedWithPowers I P instanceEnv r.body := by
  simp only [rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic, expResult, rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting]
  read_sinh_exp
  norm_num [instanceEnv, RealPowerIsDefined]

private theorem real_instance_28 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P instanceEnv c) ∧
      DefinedWithPowers I P instanceEnv r.body := by
  simp only [rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic, expResult, rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting]
  read_sinh_exp
  norm_num [instanceEnv, RealPowerIsDefined]

private theorem real_instance_31 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P instanceEnv c) ∧
      DefinedWithPowers I P instanceEnv r.body := by
  simp only [rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewritingRealExponentialQuadratic, expResult, rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting]
  read_sinh_exp
  norm_num [instanceEnv, RealPowerIsDefined]

end OSR.Rubi
