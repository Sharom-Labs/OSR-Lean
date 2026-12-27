module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter09.Section09_02Version4_16.StatedVersion4_16Rules001To018
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReadsDerivative
import Mathlib.Data.String.Basic
import OSR.Toolkit.ReductionDerivative
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_02Version4_16Rule006SinTimesFunctionReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) 
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Version4_16Rule006SinTimesFunctionReduction.conditions rubi09_02Version4_16Rule006SinTimesFunctionReduction.body rubi09_02Version4_16Rule006SinTimesFunctionReduction.result
        rubi09_02Version4_16Rule006SinTimesFunctionReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi09_02Version4_16Rule006SinTimesFunctionReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_02Version4_16Rule006SinTimesFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN ((dd _).1 hc.1.2 x hN)
  refine ⟨k1, ⟨⟨⟨hF, hc.2⟩, hc.2⟩, k2, hN⟩, ?_⟩
  linear_combination I.sin (env "a" + env "b" * x) * I.ext.fn "g" [x] * mul_inv_cancel₀ hc.2

theorem rubi09_02Version4_16Rule006SinTimesFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule006SinTimesFunctionReduction.heads rubi09_02Version4_16Rule006SinTimesFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule006SinTimesFunctionReduction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi09_02Version4_16Rule006SinTimesFunctionReduction_holds_of_laws (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule006SinTimesFunctionReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp
          [rubi09_02Version4_16Rule006SinTimesFunctionReduction.heads]) hE)⟩

theorem rubi09_02Version4_16Rule006SinTimesFunctionReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule006SinTimesFunctionReduction.heads rubi09_02Version4_16Rule006SinTimesFunctionReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule006SinTimesFunctionReduction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi09_02Version4_16Rule006SinTimesFunctionReduction_holds_of_laws (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule006SinTimesFunctionReduction.heads]) hE) (differentiableHeadHasItsMeaning_complex
          (by simp [rubi09_02Version4_16Rule006SinTimesFunctionReduction.heads]) hE)⟩

theorem rubi09_02Version4_16Rule007CosTimesFunctionReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) 
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Version4_16Rule007CosTimesFunctionReduction.conditions rubi09_02Version4_16Rule007CosTimesFunctionReduction.body rubi09_02Version4_16Rule007CosTimesFunctionReduction.result
        rubi09_02Version4_16Rule007CosTimesFunctionReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi09_02Version4_16Rule007CosTimesFunctionReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_02Version4_16Rule007CosTimesFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN ((dd _).1 hc.1.2 x hN)
  refine ⟨k1, ⟨⟨⟨hF, hc.2⟩, hc.2⟩, k2, hN⟩, ?_⟩
  linear_combination I.cos (env "a" + env "b" * x) * I.ext.fn "g" [x] * mul_inv_cancel₀ hc.2

theorem rubi09_02Version4_16Rule007CosTimesFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule007CosTimesFunctionReduction.heads rubi09_02Version4_16Rule007CosTimesFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule007CosTimesFunctionReduction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi09_02Version4_16Rule007CosTimesFunctionReduction_holds_of_laws (.realWithHeads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule007CosTimesFunctionReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp
          [rubi09_02Version4_16Rule007CosTimesFunctionReduction.heads]) hE)⟩

theorem rubi09_02Version4_16Rule007CosTimesFunctionReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule007CosTimesFunctionReduction.heads rubi09_02Version4_16Rule007CosTimesFunctionReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule007CosTimesFunctionReduction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi09_02Version4_16Rule007CosTimesFunctionReduction_holds_of_laws (.complexWithHeads E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule007CosTimesFunctionReduction.heads]) hE) (differentiableHeadHasItsMeaning_complex
          (by simp [rubi09_02Version4_16Rule007CosTimesFunctionReduction.heads]) hE)⟩

theorem rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (B : ExponentialBaseLaws I P) 
    (rd : DerivativeHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.conditions rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.body rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.result
        rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm, Bool.and_self,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hl, hpF⟩ := B.defined (env "F") (env "a") (env "b") 0 x
    (hN.mono fun v h => by simpa only [zero_mul, add_zero] using h.1.1) (.inl hc.2.1)
  have hq := L.shift (v := env "c" * P.pow (env "F") (env "a" + env "b" * x)) (e := env "p" + -1)
    (r := P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x)) (env "p") *
      (env "c" * P.pow (env "F") (env "a" + env "b" * x))⁻¹) 1 (-1) hF.1.2 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_one])
  have hX := mul_inv_cancel₀ (L.pow.ne_zero _ _ hF.1.2)
  simp only [hq.2]
  obtain ⟨hN1, hg⟩ := (rd.dom _ _).1 hF.2.2
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN1 hg
  refine ⟨⟨hF.1, hN1.self_of_nhds⟩, ⟨⟨⟨hF.1, hN1.self_of_nhds⟩, hl⟩, ⟨k2, hN1⟩, rfl, hl, hpF⟩, ?_⟩
  linear_combination env "p" * P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x))
      (env "p") * I.ln (env "F") * env "b" * I.ext.fn "g" [x] * hX

theorem rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.heads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.heads, Heads.derivative],
    fun E hE => rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction_holds_of_laws (.realWithHeads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.heads]) hE)⟩

theorem rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.heads rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.heads, Heads.derivative],
    fun E hE => rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction_holds_of_laws (.complexWithHeads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.withConstantsOffCut with id := "integration.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut" }

/-- The heads of `rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut`. -/
noncomputable def rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.heads

theorem rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReductionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction.heads] <;> decide) rubi09_02Version4_16Rule002ExpPowerTimesDerivativeReduction_holds_off_all_cuts

theorem rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (B : ExponentialBaseLaws I P) 
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.conditions rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.body rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.result
        rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm, Bool.and_self,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hl, hpF⟩ := B.defined (env "F") (env "a") (env "b") 0 x
    (hN.mono fun v h => by simpa only [zero_mul, add_zero] using h.1.1) (.inl hc.2.2.1)
  have hq := L.shift (v := env "c" * P.pow (env "F") (env "a" + env "b" * x)) (e := env "p" + -1)
    (r := P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x)) (env "p") *
      (env "c" * P.pow (env "F") (env "a" + env "b" * x))⁻¹) 1 (-1) hF.1.2 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_one])
  have hX := mul_inv_cancel₀ (L.pow.ne_zero _ _ hF.1.2)
  simp only [hq.2]
  have hN1 := hN.mono fun _ h => h.2
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN1 ((dd _).1 hc.1.2 x hN1)
  have hd := mul_ne_zero (mul_ne_zero hc.2.2.1 hc.2.2.2.1) (B.ln_ne _ hl hc.2.2.2.2)
  refine ⟨⟨hF.1, k1⟩, ⟨⟨⟨⟨hF.1, hF.2⟩, hl, hd⟩, hl, hd⟩, ⟨k2, hN1⟩, rfl, hl, hpF⟩, ?_⟩
  linear_combination env "p" * P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x))
      (env "p") * I.ln (env "F") * env "b" * I.ext.fn "g" [x] *
      (env "b" * env "p" * I.ln (env "F"))⁻¹ * hX +
    P.pow (env "c" * P.pow (env "F") (env "a" + env "b" * x)) (env "p") * I.ext.fn "g"
        [x] * mul_inv_cancel₀ hd

theorem rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction_holds_of_laws (.realWithHeads E) (.real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp
          [rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads]) hE)⟩

theorem rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction_holds_of_laws (.complexWithHeads E) (.complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads]) hE) (differentiableHeadHasItsMeaning_complex
          (by simp [rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_02Version4_16Rule003ExpPowerTimesFunctionReductionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.withConstantsOffCut with id := "integration.rubi09_02Version4_16Rule003ExpPowerTimesFunctionReductionWithConstantsOffCut" }

/-- The heads of `rubi09_02Version4_16Rule003ExpPowerTimesFunctionReductionWithConstantsOffCut`. -/
noncomputable def rubi09_02Version4_16Rule003ExpPowerTimesFunctionReductionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads

theorem rubi09_02Version4_16Rule003ExpPowerTimesFunctionReductionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_02Version4_16Rule003ExpPowerTimesFunctionReductionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_02Version4_16Rule003ExpPowerTimesFunctionReductionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction.heads] <;> decide) rubi09_02Version4_16Rule003ExpPowerTimesFunctionReduction_holds_off_all_cuts

end

end OSR.Rubi
