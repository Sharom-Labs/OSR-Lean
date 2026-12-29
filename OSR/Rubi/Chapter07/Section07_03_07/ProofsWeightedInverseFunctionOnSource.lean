module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules069To070
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import Mathlib.Data.String.Basic
import OSR.FractionalPower.LiteralPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction` where the inverse function is differentiable on the domain of the printed weight. -/
def rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource : CalculusRule := {rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction with
  legacyId := none
  id := rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.id ++ "DifferentiableOnSource"
  conditions := rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh
      (.fn "u" (.args [(.var "x")])))
        (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c")
          (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]) (.args [])]}

noncomputable def rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.conditions rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.body
        rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.result rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource, rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers, evalBodiesAsFunctionsWithPowers, L.pow.pow_neg_one,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have hcd := hc.2.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((dd _).1 hcd x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := fun h => ic.arctanh_ne _ hf
      (by linear_combination h)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.arctanh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arctanh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads
    rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.arctanh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads]) hE)⟩

theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads
    rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (.arctanh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.heads]) hE)⟩


/-- `rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction` where the inverse function is differentiable on the domain of the printed weight. -/
def rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource : CalculusRule := {rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction with
  legacyId := none
  id := rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.id ++ "DifferentiableOnSource"
  conditions := rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arctanh
      (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
        (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c")
          (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]) (.args [])]}

noncomputable def rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arctanh) (I.fnDefined .arctanh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.conditions rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.body
        rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.result rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource, rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers, evalBodiesAsFunctionsWithPowers, L.pow.pow_neg_one,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have e0 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simp only [e0, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_one] at hc
  have hpow (v : 𝕜) : (v ≠ 0 ∨ P.powDefined v (-1)) ↔ v ≠ 0 :=
    ⟨L.pow.ne_zero_of_ne_zero_or_powDefined_neg_one, Or.inl⟩
  simp only [hpow] at hc
  have hcd := hc.2.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1.1
  obtain ⟨k1, k2⟩ := rd.hasDerivAt_unknown_of_differentiableAt_comp_inv hi hN' ((dd _).1 hcd x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have hu0 : I.ext.fn "u" [x] ≠ 0 := hF'.1.2
  have hw : 1 - (I.ext.fn "u" [x])⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ hf
  have h0 : 1 + -1 * I.ext.fn "u" [x] ^ 2 ≠ 0 := by
    intro h
    refine hw ?_
    field_simp
    linear_combination -1 * h
  have e1 : (1 + -(I.ext.fn "u" [x])⁻¹ ^ 2)⁻¹ * (-1 * (I.ext.fn "u" [x] ^ 2)⁻¹) =
      (1 + -1 * I.ext.fn "u" [x] ^ 2)⁻¹ := by
    have h1 : I.ext.fn "u" [x] ^ 2 - 1 ≠ 0 := fun h => h0 (by linear_combination -1 * h)
    rw [show 1 + -(I.ext.fn "u" [x])⁻¹ ^ 2 = (I.ext.fn "u" [x] ^ 2 - 1) * (I.ext.fn "u"
        [x] ^ 2)⁻¹ by field_simp; ring,
      show 1 + -1 * I.ext.fn "u" [x] ^ 2 = -(I.ext.fn "u" [x] ^ 2 - 1) by ring]
    field_simp
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FunctionHasDerivativeAt.arctanh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arctanh) (I.ext.fn "u" [x])⁻¹)) * mul_inv_cancel₀ hdm +
    P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x) * env "b" * (env "d" *
        (env "m" + 1))⁻¹ *
      I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [x] * e1

theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads
    rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.arctanh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads]) hE)⟩

theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads
    rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (.arctanh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.heads]) hE)⟩


/-- On every nonempty source this test follows from the definedness of the printed residual. -/
theorem rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource_condition_necessary [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.conditions
      rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.body rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.result rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : ∃ t, DefinedWithPowers I P (Function.update env "x" t) rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.body) :
    ∀ c ∈ rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource.conditions, ConditionHoldsWithPowers I P env c := by
  intro c hm
  simp only [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReductionDifferentiableOnSource, List.mem_append] at hm
  rcases hm with hc' | hc'
  · exact hc c hc'
  obtain rfl := List.mem_singleton.mp hc'
  simp only [ConditionHoldsWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers,
    evalArgumentsWithPowers, true_and, and_true, evalBodiesAsFunctionsWithPowers, Expr.args,
    DefinedWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Bool.and_true, Bool.false_eq_true, zero_mul, add_zero,
    Int.cast_zero, Int.cast_one, Int.cast_neg, K.pow_neg_one]
  refine ⟨?_, (dd _).2 fun t hN => ?_⟩
  · obtain ⟨t, ht⟩ := hsome
    refine ⟨t, ?_⟩
    simpa [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, Expr.args, Expr.closed, Function.update_of_ne, K.pow_neg_one, and_comm] using ht
  · have hg := ((H env hc t (hN.mono fun z hz => by
      simpa [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, Expr.closed, Function.update_of_ne, K.pow_neg_one, and_comm] using hz)).1
      (rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction])).self_of_nhds
    simp [rubi07_03_07Rule069LinearPowerTimesLinearInArctanhOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers,
      Expr.args, Expr.closed, Function.update_of_ne, evalBodiesAsFunctions, eval, evalArguments,
      Defined, DefinedArguments, rd.dom, K.pow_neg_one] at hg
    have hf := hN.self_of_nhds
    change DifferentiableAt 𝕜 (I.fn .arctanh ∘ (fun v => I.ext.fn "u" [v])) t
    exact (ic.arctanh _ hf.1.2).differentiableAt.comp t hg.1.2.2.2

/-- On every nonempty source this test follows from the definedness of the printed residual. -/
theorem rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource_condition_necessary [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.conditions
      rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.body rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.result rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : ∃ t, DefinedWithPowers I P (Function.update env "x" t) rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.body) :
    ∀ c ∈ rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource.conditions, ConditionHoldsWithPowers I P env c := by
  intro c hm
  simp only [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReductionDifferentiableOnSource, List.mem_append] at hm
  rcases hm with hc' | hc'
  · exact hc c hc'
  obtain rfl := List.mem_singleton.mp hc'
  simp only [ConditionHoldsWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers,
    evalArgumentsWithPowers, true_and, and_true, evalBodiesAsFunctionsWithPowers, Expr.args,
    DefinedWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Bool.and_true, Bool.false_eq_true, zero_mul, add_zero,
    Int.cast_zero, Int.cast_one, Int.cast_neg, K.pow_neg_one, (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp), Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const]
  refine ⟨?_, (dd _).2 fun t hN => ?_⟩
  · obtain ⟨t, ht⟩ := hsome
    refine ⟨t, ?_⟩
    simpa [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, Expr.args, Expr.closed, Function.update_of_ne, K.pow_neg_one, and_comm] using ht
  · have hg := ((H env hc t (hN.mono fun z hz => by
      simpa [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, Expr.closed, Function.update_of_ne, K.pow_neg_one, and_comm] using hz)).1
      (rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction.integrals[0]) (by simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction])).self_of_nhds
    simp [rubi07_03_07Rule070LinearPowerTimesLinearInArccothOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers,
      Expr.args, Expr.closed, Function.update_of_ne, evalBodiesAsFunctions, eval, evalArguments,
      Defined, DefinedArguments, rd.dom, K.pow_neg_one] at hg
    have hf := hN.self_of_nhds
    have hu0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hf.1.1.2
    change DifferentiableAt 𝕜 (I.fn .arctanh ∘ (fun v => (I.ext.fn "u" [v])⁻¹)) t
    exact (ic.arctanh _ hf.1.2).differentiableAt.comp t (hg.1.2.2.2.fun_inv hu0)

end

end OSR.Rubi
