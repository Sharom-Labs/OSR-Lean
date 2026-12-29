module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Constant logarithmic phases

If `b d n = 0`, the phase is constant wherever the written logarithm has
a value, even on its cut over ℂ. No logarithm derivative is needed.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
open Section04_07_08

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

abbrev Section04_07_08.constantPhase : Condition :=
  .or (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (.eq (.var "n") (.int 0))

omit [CharZero 𝕜] in

private theorem constant_phase_zero {env : String → 𝕜}
    (h : ConditionHoldsWithPowers I P env constantPhase) : env "b" = 0 ∨ env "d" = 0 ∨ env "n" = 0 := by
  simpa only [constantPhase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    true_and, Int.cast_zero, or_assoc] using h

omit [CharZero 𝕜] in
private theorem derivative_linear (q t : 𝕜) : HasDerivAt (fun v => v * q) q t := by
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const q

private theorem constant_phase_powers (L : InterpretationLaws I P) :
    (∀ v, P.pow v 0 = 1) ∧ (∀ v, P.pow v 2 = v ^ 2) ∧ P.pow 1 (-1) = 1 ∧
    (∀ v, (∃ k : ℤ, I.toInt? (2 : 𝕜) = some k ∧ (k < 0 → v ≠ 0)) ∨ P.powDefined v 2) ∧
    ((∃ k : ℤ, I.toInt? (-1 : 𝕜) = some k ∧ (k < 0 → (1 : 𝕜) ≠ 0)) ∨ P.powDefined 1 (-1)) := by
  refine ⟨?_, L.pow.pow_two, ?_, ?_, .inr ?_⟩
  · intro v
    simpa using L.pow_int (u := v) 0
  · rw [L.pow.pow_neg_one, inv_one]
  · intro v
    exact .inl ⟨2, by exact_mod_cast I.toInt?_cast (2 : ℤ), by omega⟩
  · simpa using (L.pow_int_defined_iff_ne_zero (u := (1 : 𝕜)) (-1)).2 one_ne_zero

/-- The written primitive with a constant logarithmic phase. -/
def rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog : CalculusRule :=
  { rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm with
    id := "integration.rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog"
    legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:1"
    conditions := [.or (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (.eq (.var "n") (.int 0))] }

private theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog_of_laws (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog.conditions
      rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog.body rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog.result := by
  intro env hc t hF
  obtain ⟨hzero, htwo, hone, htDef, hd⟩ := constant_phase_powers L
  simp only [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog, rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm,
    Section04_07_08.sineExpression, Section04_07_08.cosineExpression, dTimesAPlusBTimesLogOfCTimesXPowerN, bSquaredDSquaredNSquaredPlusOne,
    Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, reciprocalExpression, variableExpression, Toolkit.squareExpression,
    aPlusBTimesLogarithmOfCTimesXPowerN, logarithmOfCoefficientTimesXPower, Toolkit.logarithmExpression] at hc hF ⊢
  have hz := constant_phase_zero (hc constantPhase (by simp))
  read_rule at hF ⊢
  have hzDef : (∃ k : ℤ, I.toInt? (2 : 𝕜) = some k ∧ (k < 0 → ¬True)) ∨ P.powDefined 0 2 := by
    simpa only [ne_eq, eq_self] using htDef 0
  rcases hz with hz | hz | hz
  all_goals
    simp only [hz, hzero, htwo, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, mul_one, hone, add_zero, zero_mul, neg_one_mul, neg_mul, neg_zero, htDef, true_and, and_true] at hF ⊢
    exact ⟨hF.mono fun _ h => ⟨⟨h, hzDef, hd⟩, h, hzDef, hd⟩, derivative_linear _ _⟩

theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog_holds_complex :
    rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog_of_laws InterpretationLaws.complex

/-- A constant logarithm on the negative real axis is within the complex chart. -/
theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog_instance_complex :
    let r := rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog
    let env : String → ℂ := fun v => if v = "n" then 0 else if v = "c" then -1 else
      if v = "a" then ((Real.pi / 2 : ℝ) : ℂ) - Complex.log (-1) else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedFormAtConstantLog, rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm,
    Section04_07_08.sineExpression, Section04_07_08.cosineExpression, dTimesAPlusBTimesLogOfCTimesXPowerN, bSquaredDSquaredNSquaredPlusOne,
    Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, reciprocalExpression, variableExpression, Toolkit.squareExpression,
    aPlusBTimesLogarithmOfCTimesXPowerN, logarithmOfCoefficientTimesXPower, Toolkit.logarithmExpression, constantPhase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, ← Complex.ofReal_sin, Real.sin_pi_div_two,
    intValue?_eq_some_iff, sub_add_cancel]

/-- The written primitive with a constant logarithmic phase. -/
def rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog : CalculusRule :=
  { rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm with
    id := "integration.rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog"
    legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:2"
    conditions := [.or (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (.eq (.var "n") (.int 0))] }

private theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog_of_laws (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog.conditions
      rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog.body rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog.result := by
  intro env hc t hF
  obtain ⟨hzero, htwo, hone, htDef, hd⟩ := constant_phase_powers L
  simp only [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog, rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm,
    Section04_07_08.sineExpression, Section04_07_08.cosineExpression, dTimesAPlusBTimesLogOfCTimesXPowerN, bSquaredDSquaredNSquaredPlusOne,
    Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, reciprocalExpression, variableExpression, Toolkit.squareExpression,
    aPlusBTimesLogarithmOfCTimesXPowerN, logarithmOfCoefficientTimesXPower, Toolkit.logarithmExpression] at hc hF ⊢
  have hz := constant_phase_zero (hc constantPhase (by simp))
  read_rule at hF ⊢
  have hzDef : (∃ k : ℤ, I.toInt? (2 : 𝕜) = some k ∧ (k < 0 → ¬True)) ∨ P.powDefined 0 2 := by
    simpa only [ne_eq, eq_self] using htDef 0
  rcases hz with hz | hz | hz
  all_goals
    simp only [hz, hzero, htwo, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, mul_one, hone, add_zero, zero_mul, neg_one_mul, neg_mul, neg_zero, htDef, true_and, and_true] at hF ⊢
    exact ⟨hF.mono fun _ h => ⟨⟨h, hzDef, hd⟩, h, hzDef, hd⟩, derivative_linear _ _⟩

theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog_holds_complex :
    rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog_of_laws InterpretationLaws.complex

/-- A constant logarithm on the negative real axis is within the complex chart. -/
theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog_instance_complex :
    let r := rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog
    let env : String → ℂ := fun v => if v = "n" then 0 else if v = "c" then -1 else
      if v = "a" then -Complex.log (-1) else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedFormAtConstantLog, rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm,
    Section04_07_08.sineExpression, Section04_07_08.cosineExpression, dTimesAPlusBTimesLogOfCTimesXPowerN, bSquaredDSquaredNSquaredPlusOne,
    Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, reciprocalExpression, variableExpression, Toolkit.squareExpression,
    aPlusBTimesLogarithmOfCTimesXPowerN, logarithmOfCoefficientTimesXPower, Toolkit.logarithmExpression, constantPhase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, ← Complex.ofReal_cos, Real.cos_pi_div_two,
    intValue?_eq_some_iff, sub_add_cancel]

/-- The written reduction with a constant logarithmic phase. -/
def rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog : CalculusRule :=
  { rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction with
    id := "integration.rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog"
    legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:3"
    conditions := [.or (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (.eq (.var "n") (.int 0))] }

private theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog.conditions
      rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog.body rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog.result rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog.integrals := by
  intro env hc t hF
  obtain ⟨hzero, htwo, hone, htDef, hd⟩ := constant_phase_powers L
  simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog, rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction] at hc hF ⊢
  have hz := constant_phase_zero (hc constantPhase (by simp))
  read_rule at hF ⊢
  simp (config := {decide := true}) only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, String.reduceEq, ite_true, ite_false]
  have hzDef : (∃ k : ℤ, I.toInt? (2 : 𝕜) = some k ∧ (k < 0 → ¬True)) ∨ P.powDefined 0 2 := by
    simpa only [ne_eq, eq_self] using htDef 0
  rcases hz with hz | hz | hz
  all_goals
    simp only [hz, hzero, htwo, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, mul_one, hone, add_zero, zero_mul, neg_one_mul, neg_mul, neg_zero, htDef, true_and, and_true] at hF ⊢
    have hu := hF.self_of_nhds.2
    have h1 := L.powDefined_sub_one_iff.2 hu
    have h2 := (L.powDefined_sub_ofNat_iff 2).2 hu
    refine ⟨?_, fun _ _ => ⟨?_, derivative_linear _ _⟩⟩
    · intro i hi
      subst i
      read_rule
      simpa only [hz, hzero, mul_one, zero_mul, add_zero, mul_zero, neg_one_mul] using
        hF.mono (fun _ h => ⟨h.1, h2⟩)
    · exact hF.mono fun _ h =>
        ⟨⟨⟨h, hzDef, hd⟩, ⟨h.1, ⟨h.1, h1⟩⟩, hzDef, hd⟩, hzDef, hzDef, hd⟩

theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog_holds_complex :
    rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog_of_laws InterpretationLaws.complex

/-- A constant logarithm on the negative real axis is within the complex chart. -/
theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog_instance_complex :
    let r := rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog
    let env : String → ℂ := fun v => if v = "n" then 0 else if v = "c" then -1 else
      if v = "a" then ((Real.pi / 2 : ℝ) : ℂ) - Complex.log (-1) else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtConstantLog, rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, constantPhase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, ← Complex.ofReal_sin, Real.sin_pi_div_two,
    intValue?_eq_some_iff, sub_add_cancel]

/-- The written reduction with a constant logarithmic phase. -/
def rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog : CalculusRule :=
  { rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction with
    id := "integration.rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog"
    legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:4"
    conditions := [.or (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (.eq (.var "n") (.int 0))] }

private theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog.conditions
      rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog.body rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog.result rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog.integrals := by
  intro env hc t hF
  obtain ⟨hzero, htwo, hone, htDef, hd⟩ := constant_phase_powers L
  simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog, rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction] at hc hF ⊢
  have hz := constant_phase_zero (hc constantPhase (by simp))
  read_rule at hF ⊢
  simp (config := {decide := true}) only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, String.reduceEq, ite_true, ite_false]
  have hzDef : (∃ k : ℤ, I.toInt? (2 : 𝕜) = some k ∧ (k < 0 → ¬True)) ∨ P.powDefined 0 2 := by
    simpa only [ne_eq, eq_self] using htDef 0
  rcases hz with hz | hz | hz
  all_goals
    simp only [hz, hzero, htwo, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, mul_one, hone, add_zero, zero_mul, neg_one_mul, neg_mul, neg_zero, htDef, true_and, and_true] at hF ⊢
    have hu := hF.self_of_nhds.2
    have h1 := L.powDefined_sub_one_iff.2 hu
    have h2 := (L.powDefined_sub_ofNat_iff 2).2 hu
    refine ⟨?_, fun _ _ => ⟨?_, derivative_linear _ _⟩⟩
    · intro i hi
      subst i
      read_rule
      simpa only [hz, hzero, mul_one, zero_mul, add_zero, mul_zero, neg_one_mul] using
        hF.mono (fun _ h => ⟨h.1, h2⟩)
    · exact hF.mono fun _ h =>
        ⟨⟨⟨h, hzDef, hd⟩, ⟨⟨h.1, h1⟩, h.1⟩, hzDef, hd⟩, hzDef, hzDef, hd⟩

theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog_holds_complex :
    rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog_of_laws InterpretationLaws.complex

/-- A constant logarithm on the negative real axis is within the complex chart. -/
theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog_instance_complex :
    let r := rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog
    let env : String → ℂ := fun v => if v = "n" then 0 else if v = "c" then -1 else
      if v = "a" then -Complex.log (-1) else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtConstantLog, rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, constantPhase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, ← Complex.ofReal_cos, Real.cos_pi_div_two,
    intValue?_eq_some_iff, sub_add_cancel]

end

end OSR.Rubi
