module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_01.StatedRules001To010
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RewrittenIntegrand
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Inverse tangent with reciprocal monomials -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient : CalculusRule := { rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting with
  id := "integration.rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:5"
  conditions := [.ne (.var "c") (.int 0)] }

theorem rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient.conditions
      rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient.body rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient.result rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env hc t ht => by
    simp only [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient, rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting] at hc ht ⊢
    read_rule at hc ht ⊢
    have hx : P.powDefined t (env "n") := by tauto
    obtain ⟨d1, e1⟩ := pow_neg_mul_inv_eq_inv_mul_pow (c := env "c") L hx
    have h0 := inv_ne_zero (mul_ne_zero hc (L.alg.ne_zero _ _ hx))
    rw [e1, inv_inv]
    exact ⟨by tauto, rfl⟩

theorem rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient_holds_real :
    rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient.HoldsForAllExponents .real :=
  rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient_holds_of_laws (.real)

theorem rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient_holds_complex :
    rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingWithNonzeroCoefficient_holds_of_laws (.complex)

def rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions : CalculusRule := { rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting with
  id := "integration.rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m:6"
  conditions := [] }

theorem rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions.conditions
      rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions.body rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions.result rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions.integrals :=
  L.reduction_holds_of_rewritten_integrand (by decide) fun env _ t ht => by
    simp only [rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions, rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting, Toolkit.powerExpression, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.arctangentExpression] at ht ⊢
    read_rule at ht ⊢
    have hx : P.powDefined t (env "n") := by tauto
    have w0 : env "c" * P.pow t (env "n") ≠ 0 := by tauto
    have c0 := left_ne_zero_of_mul w0
    obtain ⟨d1, e1⟩ := pow_neg_mul_inv_eq_inv_mul_pow (c := env "c") L hx
    rw [e1]
    exact ⟨by tauto, rfl⟩

theorem rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions_holds_real :
    rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions_holds_of_laws (.real)

theorem rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions_holds_complex :
    rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewritingWithoutSelectionConditions_holds_of_laws (.complex)

end OSR.Rubi
