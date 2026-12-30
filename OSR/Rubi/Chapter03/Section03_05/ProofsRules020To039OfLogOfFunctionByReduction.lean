module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule
import OSR.Rubi.Chapter03.Section03_05.RefutationsOfLogarithmResidualsAtJumps -- shake: keep (export discovers these refutations here)

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated.heads rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated.heads rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi03_05Rule031LogOfFunctionReduction` where the inner function is differentiable. -/
def rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi03_05Rule031LogOfFunctionReduction with
  id := rubi03_05Rule031LogOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi03_05Rule031LogOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .ln
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.conditions rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.body
        rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.result rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction, rubi03_05Rule031LogOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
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
  obtain ⟨hu, hf⟩ := hF
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN ((dd _).1 hc.2 x hN)
  have h0 := lc.ln_ne _ hf
  refine ⟨⟨k1, ⟨hu, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.ln lc hf rfl⟩, ?_⟩
  ring

theorem rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.heads
    rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction` where the inner function is differentiable. -/
def rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction with
  id := rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .ln
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.conditions rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.body
        rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.result rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction, rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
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
  have hcd := hc.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((dd _).1 hcd x hN')
  have h0 := lc.ln_ne _ hf
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "a" + env "b" * x) (e := env "m" + 1)
    (r := P.pow (env "a" + env "b" * x) (env "m") * (env "a" + env "b" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "a" + env "b" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "a" + env "b" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.ln lc hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "a" + env "b" * x) (env "m") * (I.ln (I.ext.fn "u"
      [x]))) * mul_inv_cancel₀ hdm

theorem rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.heads
    rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction` where the inner function is differentiable. -/
def rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction with
  id := rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .ln (.fn "w" (.args
      [(.var "x")])))))]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args
        [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .ln (.fn "v" (.args [(.var "x")])))))]) (.args
        [])]}

noncomputable def rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.conditions rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.body
        rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.result rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction, rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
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
  obtain ⟨⟨-, hc1⟩, -, hc2⟩ := hc
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi (hN.mono fun _ h => h.1) ((dd _).1 hc1 x hN)
  obtain ⟨k3, k4⟩ := rd.derivative_head_defined_and_eq_at_inner hi (hN.mono fun _ h => h.2)
    ((dd _).1 hc2 x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have hw0 := lc.ln_ne _ hF.2.2
  have hF' := hF.1
  have hf := hF'.2
  have hu := hF'.1
  have h0 := lc.ln_ne _ hf
  refine ⟨⟨⟨⟨hF.2, k1⟩, hu, h0⟩, ⟨hF', k3⟩, hF.2.1, hw0⟩, ⟨hF, ⟨k2, FunctionHasDerivativeAt.ln lc hf rfl⟩, k4,
    FunctionHasDerivativeAt.ln lc hF.2.2 rfl⟩, ?_⟩
  ring

theorem rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.heads
    rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi03_05Rule036ExpTimesLogOfFunctionReduction` where the inner function is differentiable. -/
def rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm : CalculusRule := {rubi03_05Rule036ExpTimesLogOfFunctionReduction with
  id := rubi03_05Rule036ExpTimesLogOfFunctionReduction.id ++ "DifferentiableLogarithm"
  conditions := rubi03_05Rule036ExpTimesLogOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .ln
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm_holds_of_laws (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (he : ∀ u p, I.lnDefined u → P.powDefined u p ∧ P.pow u p = I.exp (I.ln u * p))
    (hx : ∀ v, HasDerivAt I.exp (I.exp v) v)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.conditions rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.body
        rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.result rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.integrals := by
  intro env hc t hN
  simp only [rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm, rubi03_05Rule036ExpTimesLogOfFunctionReduction, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.map_cons, List.map_nil, assignmentWithIntegralValues, List.mem_cons,
        or_false,
    forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
        DefinedArguments, DefinedArgumentsWithPowers,
    DefinedWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers, (dd _)] at hc hN ⊢
  have hN' : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
      hN.mono fun v hv => hv.2
  obtain ⟨ha', -, hdu⟩ := hc
  have ha : env "a" ≠ 0 := by simpa using ha'
  obtain ⟨-, k2, -⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' (hdu t hN')
  have hk := (eventually_eventually_nhds.2 hN').mono fun v hv => (rd.derivative_head_defined_and_eq_at_inner hi hv (hdu v hv)).1
  have hU0 := lc.ln_ne _ hN'.self_of_nhds.2
  have hl := hasDerivAt_fun_comp (f := fun v => I.ext.fn "u" [v]) (lc.ln _ hN'.self_of_nhds.2) k2
  have hm := hl.fun_mul ((hasDerivAt_id' t).const_mul (env "a"))
  have hp := (hasDerivAt_fun_comp (f := fun v => I.ln (I.ext.fn "u" [v]) * (env "a" * v))
      (hx _) hm).congr_of_eventuallyEq
    (hN'.mono fun v hv => (he _ (env "a" * v) hv.2).2)
  rw [← (he _ _ hN'.self_of_nhds.2).2] at hp
  have hs : P.pow (I.ext.fn "u" [t]) (env "a" * t + -1) =
      P.pow (I.ext.fn "u" [t]) (env "a" * t) * (I.ext.fn "u" [t])⁻¹ := by
    simpa using K.pow_add_int _ (env "a" * t) (-1) hU0
  constructor
  · filter_upwards [hN', hk] with v hv hkv
    exact ⟨⟨hv.1, .inr (he _ _ hv.2).1⟩, hkv⟩
  · intro Φ hΦ
    constructor
    · filter_upwards [hN] with v hv
      exact ⟨hv.1, .inl ⟨rfl, -1, I.toInt?_cast _, fun _ => ha⟩⟩
    · refine ((hp.mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
      push_cast
      rw [show env "a" * t + -1 * 1 = env "a" * t + -1 by ring]
      rw [K.pow_neg_one, mul_one, hs]
      field_simp
      ring

theorem rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.heads
    rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
        (.ln_real E)
      (fun u p hu => ⟨.inl hu, Real.rpow_def_of_pos hu p⟩) Real.hasDerivAt_exp
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm.heads]) hE)⟩

end

end OSR.Rubi
