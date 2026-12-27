module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Registry
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi05_03_07Rule069ArctanOfFunctionReduction` where the inner function is differentiable. -/
def rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi05_03_07Rule069ArctanOfFunctionReduction with
  id := rubi05_03_07Rule069ArctanOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07Rule069ArctanOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.conditions rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.body
        rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.result rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule069ArctanOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hu, hf⟩ := hF
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN ((dd _).1 hc.2 x hN)
  have h0 := ac.ne _ hf
  refine ⟨⟨k1, ⟨hu, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arctan ac hf rfl⟩, ?_⟩
  ring

theorem rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.heads
    rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
        (.arctan_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07Rule070ArccotOfFunctionReduction` where the inner function is differentiable. -/
def rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi05_03_07Rule070ArccotOfFunctionReduction with
  id := rubi05_03_07Rule070ArccotOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07Rule070ArccotOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))]) (.args [])]}

noncomputable def rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.conditions rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.body
        rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.result rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule070ArccotOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_one] at hc
  have hF' := hF
  have hf := hF.2
  have hu := hF.1.1
  obtain ⟨k1, k2⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv hi hN ((dd _).1 hc.2 x hN)
  have hu0 : I.ext.fn "u" [x] ≠ 0 := hF'.1.2
  have hw : 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 := ac.ne _ hf
  have h0 : 1 + I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine hw ?_
    field_simp
    linear_combination h
  have e1 : (1 + (I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) = -1 *
      (1 + I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 + 1 ≠ 0 := fun h => h0 (by linear_combination h)
    rw [show 1 + (I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) * (I.ext.fn "u"
        [x] ^ 2)⁻¹ by field_simp,
      show 1 + I.ext.fn "u" [x] ^ 2 = (I.ext.fn "u" [x] ^ 2 + 1) by ring]
    field_simp
  refine ⟨⟨k1, hu, h0⟩, ⟨hF, k2, FunctionHasDerivativeAt.arctan ac hf rfl⟩, ?_⟩
  linear_combination x * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [x] * e1

theorem rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.heads
    rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
        (.arctan_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction` where the inner function is differentiable. -/
def rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction with
  id := rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .ln (.fn "w"
      (.args [(.var "x")])))))]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args
        [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .arctan (.fn "v" (.args [(.var "x")])))))])
        (.args [])]}

noncomputable def rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I)
    (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (hi1 : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.conditions rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.body
        rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.result rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨⟨-, hc1⟩, -, hc2⟩ := hc
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi (hN.mono fun _ h => h.1) ((dd _).1 hc1 x hN)
  obtain ⟨k3, k4⟩ := rd.derivative_head_defined_and_eq_at_inner hi1 (hN.mono fun _ h => h.2)
    ((dd _).1 hc2 x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have hw0 := lc.ln_ne _ hF.2.2
  have hF' := hF.1
  have hf := hF'.2
  have hu := hF'.1
  have h0 := ac.ne _ hf
  refine ⟨⟨⟨⟨hF.2, k1⟩, hu, h0⟩, ⟨hF', k3⟩, hF.2.1, hw0⟩, ⟨hF, ⟨k2, FunctionHasDerivativeAt.arctan ac hf rfl⟩, k4,
    FunctionHasDerivativeAt.ln lc hF.2.2 rfl⟩, ?_⟩
  ring

theorem rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads
    rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
        (LogDerivativeLaws.real_with_heads E) (.arctan_real E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction` where the inner function is differentiable. -/
def rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction with
  id := rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int 0)
      (.app1 .ln (.fn "w" (.args [(.var "x")])))))]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args
        [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")]))
        (.int (-1))))))]) (.args [])]}

noncomputable def rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I)
    (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (hi1 : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.conditions rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.body
        rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.result rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_one] at hc
  obtain ⟨⟨-, hc1⟩, -, hc2⟩ := hc
  obtain ⟨k1, k2⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv hi (hN.mono fun _ h => h.1) ((dd _).1 hc1 x hN)
  obtain ⟨k3, k4⟩ := rd.derivative_head_defined_and_eq_at_inner hi1 (hN.mono fun _ h => h.2)
    ((dd _).1 hc2 x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have hw0 := lc.ln_ne _ hF.2.2
  have hF' := hF.1
  have hf := hF'.2
  have hu := hF'.1.1
  have hu0 : I.ext.fn "v" [x] ≠ 0 := hF'.1.2
  have hw : 1 + (I.ext.fn "v" [x])⁻¹ ^ 2 ≠ 0 := ac.ne _ hf
  have h0 : 1 + I.ext.fn "v" [x] ^ 2 ≠ 0 := by
    intro h
    refine hw ?_
    field_simp
    linear_combination h
  have e1 : (1 + (I.ext.fn "v" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "v" [x] ^ 2)⁻¹) = -1 *
      (1 + I.ext.fn "v" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "v" [x] ^ 2 + 1 ≠ 0 := fun h => h0 (by linear_combination h)
    rw [show 1 + (I.ext.fn "v" [x])⁻¹ ^ 2 = (I.ext.fn "v" [x] ^ 2 + 1) * (I.ext.fn "v"
        [x] ^ 2)⁻¹ by field_simp,
      show 1 + I.ext.fn "v" [x] ^ 2 = (I.ext.fn "v" [x] ^ 2 + 1) by ring]
    field_simp
  refine ⟨⟨⟨⟨hF.2, k1⟩, hu, h0⟩, ⟨hF', k3⟩, hF.2.1, hw0⟩, ⟨hF, ⟨k2, FunctionHasDerivativeAt.arctan ac hf rfl⟩, k4,
    FunctionHasDerivativeAt.ln lc hF.2.2 rfl⟩, ?_⟩
  linear_combination x * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [x] * I.ln
      (I.ext.fn "w" [x]) * e1

theorem rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads
    rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
        (LogDerivativeLaws.real_with_heads E) (.arctan_real E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction.heads]) hE)⟩

/-- `rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts` where the inner function is differentiable. -/
def rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction : CalculusRule := {rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with
  id := rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.id ++ "DifferentiableFunction"
  conditions := rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .arctan
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction_holds_of_laws (K : PowerDerivativeLaws I P) (ac : ArctanDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.arctan I.arctanDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.conditions rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.body
        rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.result rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.integrals := by
  intro env hc t hN Φ hΦ
  simp only [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.map_cons, List.map_nil, assignmentWithIntegralValues, List.mem_cons,
        or_false,
    forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, true_or, or_true, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, Bool.and_self, eval,
        evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
    DefinedWithPowers, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, (dd _)] at hc hN hΦ ⊢
  obtain ⟨-, -, hdu⟩ := hc
  have hN' := hN.mono fun v hv => hv.2
  obtain ⟨-, k2, -⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' (hdu t hN')
  have hk := (eventually_eventually_nhds.2 hN').mono fun v hv => (rd.derivative_head_defined_and_eq_at_inner hi hv (hdu v hv)).1
  have h2 : ∀ u : 𝕜, P.pow u ((2 : ℤ) : 𝕜) = u ^ 2 := fun u => by
    rw [K.pow_int]; exact zpow_ofNat u 2
  have hq : ∀ v, I.arctanDefined (I.ext.fn "u" [v]) →
      ((1 : ℤ) : 𝕜) + P.pow (I.ext.fn "u" [v]) ((2 : ℤ) : 𝕜) ≠ 0 := fun v hv => by
    rw [h2, Int.cast_one]; exact ac.ne _ hv
  refine ⟨⟨hN.mono fun v hv => hv.1, ?_⟩, hN', ?_⟩
  · filter_upwards [hN', hk] with v hv hkv
    exact ⟨hkv, ⟨hv.1, .inl ⟨rfl, 2, I.toInt?_cast _, fun h => absurd h (by norm_num)⟩⟩,
      .inl ⟨rfl, -1, I.toInt?_cast _, fun _ => hq v hv.2⟩⟩
  · have ha := ((hasDerivAt_fun_comp (f := fun v => I.ext.fn "u" [v]) (ac.arctan _ hN'.self_of_nhds.2)
      k2).const_mul (env "b")).const_add (env "a")
    refine ((ha.fun_mul hΦ.1).add ((hΦ.2.const_mul (env "b")).const_mul _)).congr_deriv ?_
    rw [h2]
    push_cast
    rw [K.pow_neg_one]
    ring

theorem rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads
    rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
        (.arctan_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction.heads]) hE)⟩

end

end OSR.Rubi
