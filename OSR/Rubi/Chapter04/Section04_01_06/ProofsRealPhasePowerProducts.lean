module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.PowerIdentities

@[expose] public noncomputable section

/-! # Products of real powers in reciprocal trigonometric rewrites -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_phase_product {u v n : ℝ}
    (hu : PowerExtension.real.powDefined u n) (hv : PowerExtension.real.powDefined v n) :
    PowerExtension.real.powDefined (u * v) n ∧ (u * v) ^ n = u ^ n * v ^ n := by
  by_cases h : ∃ k : ℤ, n = k
  · obtain ⟨k, rfl⟩ := h
    exact ⟨Or.inr ⟨mul_ne_zero (PowerDerivativeLaws.real.ne_zero _ _ hu)
      (PowerDerivativeLaws.real.ne_zero _ _ hv), k, rfl⟩, by simp only [Real.rpow_intCast, mul_zpow]⟩
  · have hu' := hu.resolve_right fun h' => h h'.2
    have hv' := hv.resolve_right fun h' => h h'.2
    exact ⟨Or.inl (mul_pos hu' hv'), Real.mul_rpow hu'.le hv'.le⟩

private theorem real_phase_product_neg {u v n : ℝ}
    (hu : PowerExtension.real.powDefined u n) (hv : PowerExtension.real.powDefined v (-n)) :
    PowerExtension.real.powDefined (u * v) n ∧ (u * v) ^ n ≠ 0 ∧
      (u⁻¹ : ℝ) ^ n * v ^ (-n) = ((u * v) ^ n)⁻¹ := by
  obtain ⟨du, eu⟩ := (PowerIdentities.realWithHeads HeadInterpretation.none).inv _ _ hu
  have dv := InterpretationLaws.real.pow_neg_defined hv
  rw [neg_neg] at dv
  obtain ⟨dp, ep⟩ := real_phase_product hu dv
  have h := InterpretationLaws.real.pow_neg dv
  refine ⟨dp, InterpretationLaws.real.pow_ne dp, ?_⟩
  change v ^ (-n) = (v ^ n)⁻¹ at h
  change (u⁻¹ : ℝ) ^ (-n) = u ^ n at eu
  have g := InterpretationLaws.real.pow_neg du
  change (u⁻¹ : ℝ) ^ (-(-n)) = ((u⁻¹ : ℝ) ^ (-n))⁻¹ at g
  simpa only [neg_neg, eu, h, ep, mul_inv_rev, mul_comm] using congrArg (fun w : ℝ => w * (v ^ n)⁻¹) g

/-- The real power product is defined whenever both written source factors are defined. -/
def rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder : CalculusRule := { rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting with
  id := "integration.rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:46"
  conditions := [] }

theorem rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder_holds_real : rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (disch := decide) [rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder, rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting,
    AllConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, FieldInterpretation.real, PowerExtension.real,
    Toolkit.productExpression, Toolkit.powerExpression, Toolkit.sumExpression, Toolkit.variableExpression,
    RealFunctions.sec, Real.tan_eq_sin_div_cos, div_eq_mul_inv] at hc hF ⊢
  let u := Real.cos (env "d" + env "e" * x)
  let v := Real.sin (env "d" + env "e" * x)
  let Q := env "a" + env "b" * u⁻¹ + env "c" * (v * u⁻¹)
  have hu : u ≠ 0 := hF.2.1
  have he : env "b" + env "a" * u + env "c" * v = u * Q := by
    dsimp [Q]; field_simp; ring
  change (PowerExtension.real.powDefined (env "b" + env "a" * u + env "c" * v) (env "n")) ∧
    (env "b" + env "a" * u + env "c" * v) ^ env "n" = u ^ env "n" * Q ^ env "n"
  rw [he]
  exact ⟨(real_phase_product hF.1 hF.2.2).1, (real_phase_product hF.1 hF.2.2).2⟩

theorem rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder_instance_real :
    let r := rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder
    let env : String → ℝ := fun s => if s = "d" then Real.pi / 4 else if s = "n" then 1 / 2
      else if s = "m" then -1 / 2 else if s = "x" ∨ s = "e" ∨ s = "b" ∨ s = "c" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder, rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, RealFunctions.sec, RealFunctions.csc,
    Toolkit.productExpression, Toolkit.powerExpression, Toolkit.sumExpression, Toolkit.variableExpression,
    Real.cos_pi_div_four, Real.sin_pi_div_four, intValue?_eq_some_iff]

/-- The real power product is defined whenever both written source factors are defined. -/
def rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder : CalculusRule := { rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting with
  id := "integration.rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:47"
  conditions := [] }

theorem rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder_holds_real : rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (disch := decide) [rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder, rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting,
    AllConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, FieldInterpretation.real, PowerExtension.real,
    Toolkit.productExpression, Toolkit.powerExpression, Toolkit.sumExpression, Toolkit.variableExpression,
    RealFunctions.csc, Real.cot_eq_cos_div_sin,
    div_eq_mul_inv] at hc hF ⊢
  let u := Real.sin (env "d" + env "e" * x)
  let v := Real.cos (env "d" + env "e" * x)
  let Q := env "a" + env "b" * u⁻¹ + env "c" * (v * u⁻¹)
  have hu : u ≠ 0 := hF.2.1
  have he : env "b" + env "a" * u + env "c" * v = u * Q := by
    dsimp [Q]; field_simp; ring
  change (PowerExtension.real.powDefined (env "b" + env "a" * u + env "c" * v) (env "n")) ∧
    (env "b" + env "a" * u + env "c" * v) ^ env "n" = u ^ env "n" * Q ^ env "n"
  rw [he]
  exact ⟨(real_phase_product hF.1 hF.2.2).1, (real_phase_product hF.1 hF.2.2).2⟩

theorem rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder_instance_real :
    let r := rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder
    let env : String → ℝ := fun s => if s = "d" then Real.pi / 4 else if s = "n" then 1 / 2
      else if s = "m" then -1 / 2 else if s = "x" ∨ s = "e" ∨ s = "b" ∨ s = "c" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder, rubi04_01_06Rule053SinPowerTimesPowerOfLinearInCscAndCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, RealFunctions.sec, RealFunctions.csc,
    Toolkit.productExpression, Toolkit.powerExpression, Toolkit.sumExpression, Toolkit.variableExpression,
    Real.cos_pi_div_four, Real.sin_pi_div_four, intValue?_eq_some_iff]

/-- The real power product is defined whenever both written source factors are defined. -/
def rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder : CalculusRule := { rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting with
  id := "integration.rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:50"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder_holds_real : rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (disch := decide) [rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder, rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, FieldInterpretation.real, PowerExtension.real,
    RealFunctions.sec, Real.tan_eq_sin_div_cos, div_eq_mul_inv] at hc hF ⊢
  let u := Real.cos (env "d" + env "e" * x)
  let v := Real.sin (env "d" + env "e" * x)
  let Q := env "a" + env "b" * u⁻¹ + env "c" * (v * u⁻¹)
  have hu : u ≠ 0 := hF.1.1
  have he : env "b" + env "a" * u + env "c" * v = u * Q := by
    dsimp [Q]; field_simp; ring
  have hm : env "m" = -env "n" := by linear_combination hc
  rw [hm] at hF ⊢
  have h := real_phase_product_neg (u := u) (v := Q) hF.1.2 hF.2.2
  rw [show env "b" + env "a" * Real.cos (env "d" + env "e" * x) +
    env "c" * Real.sin (env "d" + env "e" * x) = u * Q from he]
  exact ⟨⟨h.1, h.2.1⟩, h.2.2.symm⟩

theorem rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder_instance_real :
    let r := rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder
    let env : String → ℝ := fun s => if s = "d" then Real.pi / 4 else if s = "n" then 1 / 2
      else if s = "m" then -1 / 2 else if s = "x" ∨ s = "e" ∨ s = "b" ∨ s = "c" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewritingAtArbitraryRealOrder, rubi04_01_06Rule056SecPowerTimesPowerOfLinearInSecAndTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, RealFunctions.sec, RealFunctions.csc,
    Toolkit.productExpression, Toolkit.powerExpression, Toolkit.sumExpression, Toolkit.variableExpression,
    Real.cos_pi_div_four, Real.sin_pi_div_four, intValue?_eq_some_iff]

/-- The real power product is defined whenever both written source factors are defined. -/
def rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder : CalculusRule := { rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting with
  id := "integration.rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:51"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder_holds_real : rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (disch := decide) [rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder, rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, FieldInterpretation.real, PowerExtension.real,
    RealFunctions.csc, Real.cot_eq_cos_div_sin,
    div_eq_mul_inv] at hc hF ⊢
  let u := Real.sin (env "d" + env "e" * x)
  let v := Real.cos (env "d" + env "e" * x)
  let Q := env "a" + env "b" * u⁻¹ + env "c" * (v * u⁻¹)
  have hu : u ≠ 0 := hF.1.1
  have he : env "b" + env "a" * u + env "c" * v = u * Q := by
    dsimp [Q]; field_simp; ring
  have hm : env "m" = -env "n" := by linear_combination hc
  rw [hm] at hF ⊢
  have h := real_phase_product_neg (u := u) (v := Q) hF.1.2 hF.2.2
  rw [show env "b" + env "a" * Real.sin (env "d" + env "e" * x) +
    env "c" * Real.cos (env "d" + env "e" * x) = u * Q from he]
  exact ⟨⟨h.1, h.2.1⟩, h.2.2.symm⟩

theorem rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder_instance_real :
    let r := rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder
    let env : String → ℝ := fun s => if s = "d" then Real.pi / 4 else if s = "n" then 1 / 2
      else if s = "m" then -1 / 2 else if s = "x" ∨ s = "e" ∨ s = "b" ∨ s = "c" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewritingAtArbitraryRealOrder, rubi04_01_06Rule057CscPowerTimesPowerOfLinearInCscAndCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, RealFunctions.sec, RealFunctions.csc,
    Toolkit.productExpression, Toolkit.powerExpression, Toolkit.sumExpression, Toolkit.variableExpression,
    Real.cos_pi_div_four, Real.sin_pi_div_four, intValue?_eq_some_iff]

end OSR.Rubi
