module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules017To018
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction` where the inverse function is differentiable on the domain of the printed weight. -/
def rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource : CalculusRule := {rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction with
  legacyId := none
  id := rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.id ++ "DifferentiableOnSource"
  conditions := rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .arcsinh
      (.fn "u" (.args [(.var "x")])))
        (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c")
          (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]) (.args [])]}

noncomputable def rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (hi : HasDifferentiableInverseOn (I.fn .arcsinh) (I.fnDefined .arcsinh))
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.conditions rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.body
        rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.result rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource, rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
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
  have hcd := hc.2.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((dd _).1 hcd x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have hr := ic.arcsinh_root _ hf
  have h0 := L.root_ne_zero hr.1 hr.2
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := P.pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr.1⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2,
      FunctionHasDerivativeAt.arcsinh ic hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      (I.fn .arcsinh) (I.ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads
    rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (.arcsinh_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads]) hE) (differentiableHeadHasItsMeaning_real
          (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads]) hE)⟩

theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads
    rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
        (.arcsinh_complex E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads]) hE)
          (differentiableHeadHasItsMeaning_complex (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.heads]) hE)⟩


/-- On every nonempty source this test follows from the definedness of the printed residual. -/
theorem rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource_condition_necessary [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (H : ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.conditions
      rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.body rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.result rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.integrals)
    (env : String → 𝕜) (hc : ∀ c ∈ rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.conditions, ConditionHoldsWithPowers I P env c)
    (hsome : ∃ t, DefinedWithPowers I P (Function.update env "x" t) rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.body) :
    ∀ c ∈ rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource.conditions, ConditionHoldsWithPowers I P env c := by
  intro c hm
  simp only [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReductionDifferentiableOnSource, List.mem_append] at hm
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
    simpa [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, Expr.args, Expr.closed, Function.update_of_ne, K.pow_neg_one, and_comm] using ht
  · have hg := ((H env hc t (hN.mono fun z hz => by
      simpa [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
        evalArgumentsWithPowers, Expr.args, Expr.closed, Function.update_of_ne, K.pow_neg_one, and_comm] using hz)).1
      (rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction.integrals[0]) (by simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction])).self_of_nhds
    simp [rubi07_01_06Rule018LinearPowerTimesLinearInArcsinhOfFunctionReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers,
      Expr.args, Expr.closed, Function.update_of_ne, evalBodiesAsFunctions, eval, evalArguments,
      Defined, DefinedArguments, rd.dom, K.pow_neg_one] at hg
    have hf := hN.self_of_nhds
    change DifferentiableAt 𝕜 (I.fn .arcsinh ∘ (fun v => I.ext.fn "u" [v])) t
    exact (ic.arcsinh _ hf.1.2).differentiableAt.comp t hg.1.2.2.2

end

end OSR.Rubi
