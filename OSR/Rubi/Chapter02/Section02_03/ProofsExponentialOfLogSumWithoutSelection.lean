module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules032To097AndVersion4_16Rules028To030WithFunctionsInPlaceOfConstants
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Distribute an exponential over a sum containing a logarithm -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep both factors as exponentials. Integer powers of a base on the cut are defined,
    even when the separate noninteger powers in the split form are not. -/
def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials : CalculusRule :=
  { rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables with
    id := "integration.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:83"
    conditions := []
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.fn "u" (.args [.var "x"]))
        (.app1 .exp (.app2 .mul (.app2 .mul (.var "a") (.fn "v" (.args [.var "x"]))) (.app1 .ln (.var "F")))))
      (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b"))
        (.app1 .ln (.fn "z" (.args [.var "x"])))) (.app1 .ln (.var "F")))))] }

def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials.heads : List HeadSemantics := []

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials.heads
      rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials,
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables,
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting, variableExpression] at ht ⊢
  read_rule at ht ⊢
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at ht
  obtain ⟨hu, ⟨hv, hz, hl⟩, hp⟩ := ht
  have hFn : env "F" ≠ 0 := L.pow.ne_zero _ _ hp
  refine ⟨fun _ => 0, fun _ => 1, 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · exact ⟨⟨hu, hv, hFn⟩, ⟨hz, hl⟩, hFn⟩
  · simp only [zero_add, one_mul, FieldInterpretation.withHeadInterpretation]
    change (E.fn "u" [t] * Complex.exp (env "a" * E.fn "v" [t] * Complex.log (env "F"))) *
      Complex.exp (env "a" * env "b" * Complex.log (E.fn "z" [t]) * Complex.log (env "F")) =
      E.fn "u" [t] * env "F" ^ (env "a" * (E.fn "v" [t] + env "b" * Complex.log (E.fn "z" [t])))
    rw [Complex.cpow_def_of_ne_zero hFn, mul_assoc, ← Complex.exp_add]
    congr 2
    ring

/-- Over the reals the written logarithm of the exponential base needs a positive base. -/
def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentialsOnRealLogDomain : CalculusRule := { rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials with
  id := "integration.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentialsOnRealLogDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:83"
  conditions := [.gt (.var "F") (.int 0)] }

def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentialsOnRealLogDomain.heads : List HeadSemantics := []

theorem rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentialsOnRealLogDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentialsOnRealLogDomain.heads
      rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentialsOnRealLogDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentialsOnRealLogDomain.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentialsOnRealLogDomain, rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingWithSplitExponentials,
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables,
    rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting, variableExpression] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at ht
  obtain ⟨hu, ⟨hv, hz, hl⟩, _⟩ := ht
  have hFn : 0 < env "F" := hc
  refine ⟨fun _ => 0, fun _ => 1, 0, fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · exact ⟨⟨hu, hv, hFn⟩, ⟨hz, hl⟩, hFn⟩
  · simp only [zero_add, one_mul, FieldInterpretation.withHeadInterpretation]
    change (E.fn "u" [t] * Real.exp (env "a" * E.fn "v" [t] * Real.log (env "F"))) *
      Real.exp (env "a" * env "b" * Real.log (E.fn "z" [t]) * Real.log (env "F")) =
      E.fn "u" [t] * env "F" ^ (env "a" * (E.fn "v" [t] + env "b" * Real.log (E.fn "z" [t])))
    rw [Real.rpow_def_of_pos hFn, mul_assoc, ← Real.exp_add]
    congr 2
    ring

end OSR.Rubi
