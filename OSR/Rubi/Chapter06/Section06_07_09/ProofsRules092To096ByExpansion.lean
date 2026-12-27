module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules080To096
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws_linear [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have e1 := L.fn.sinh_exp (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  have e2 := L.fn.exp_neg (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  refine ⟨?_, ?_⟩
  · tauto
  · rw [e1, e2]; ring

theorem rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion_holds_complex : rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule093SinhOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws_linear InterpretationLaws.complex

theorem rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws_linear [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have e1 := L.fn.cosh_exp (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  have e2 := L.fn.exp_neg (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  refine ⟨?_, ?_⟩
  · tauto
  · rw [e1, e2]; ring

theorem rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion_holds_complex : rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule094CoshOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws_linear InterpretationLaws.complex

theorem rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws_linear [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
      env "n" = n at *
  have e1 := L.fn.sinh_exp (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  have e2 := L.fn.exp_neg (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  refine ⟨?_, ?_⟩
  · tauto
  · rw [e1, e2]; ring

theorem rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion_holds_complex : rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule095XPowerTimesSinhOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws_linear InterpretationLaws.complex

theorem rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws_linear [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.conditions rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.body rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.result rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
      env "n" = n at *
  have e1 := L.fn.cosh_exp (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  have e2 := L.fn.exp_neg (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  refine ⟨?_, ?_⟩
  · tauto
  · rw [e1, e2]; ring

theorem rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion_holds_complex : rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule096XPowerTimesCoshOfSquareOfLinearInLogOfXPowerExpansion_holds_of_laws_linear InterpretationLaws.complex

theorem rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.conditions rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.body
        rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.result rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate, expReduceWithConditionBNonzero, ruleCoshSinhCombinationPowerToExponential,
      derivedRuleFromRubiFile, aTimesFirstPlusBTimesSecondHyperbolic, conditionASquaredEqualsBSquared, variableExpression,
      Toolkit.productExpression, powerExpression,
      uTimesPowerNOfATimesExponential, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v" = v at *
  obtain ⟨hq, h0⟩ := hc
  have e1 := cosh_sinh_combination_eq_exp_of_sq_eq (I.fn .sinh) (I.fn .cosh) I.exp
    (fun t => by rw [L.fn.sinh_exp, L.fn.cosh_exp]; ring)
    (fun t => by rw [L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_neg]; ring) a b v
        (by linear_combination hq) h0
  rw [e1] at hF ⊢
  exact ⟨⟨h0, hF.2⟩, .inl rfl⟩

theorem rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_real : rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_off_all_cuts : rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate.HoldsOffAllCuts .complex :=
    rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
