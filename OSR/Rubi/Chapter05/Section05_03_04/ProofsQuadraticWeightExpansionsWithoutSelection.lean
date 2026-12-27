module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules093To104WithPowersOfLinearInArccotOrArctan
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Quadratic binomial expansions with arbitrary inverse-tangent weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion with
  id := "integration.rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:93"
  offCutComplex := []
  conditions := [.ne (.var "e") (.int 0)] }

def rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.conditions
      rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.body rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.result rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions, rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "q" = q, env "d" = d, env "e" = e at *
  have hm : P.powDefined x m := by tauto
  have hq : P.powDefined (d + e * x ^ 2) q := by tauto
  have hX := L.shift (v := x) (e := m + -1 * 2) (r := P.pow x m * (x ^ 2)⁻¹)
    1 (-2) hm rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hQ := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2))
    1 1 hq rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hx : x ≠ 0 := L.pow.ne_zero _ _ hm
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hX.2, hQ.2, one_mul]
  field_simp
  ring

theorem rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion with
  id := "integration.rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:102"
  offCutComplex := []
  conditions := [.ne (.var "e") (.int 0)] }

def rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.conditions
      rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.body rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.result rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions, rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "q" = q, env "d" = d, env "e" = e at *
  have hm : P.powDefined x m := by tauto
  have hq : P.powDefined (d + e * x ^ 2) q := by tauto
  have hX := L.shift (v := x) (e := m + -1 * 2) (r := P.pow x m * (x ^ 2)⁻¹)
    1 (-2) hm rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hQ := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2))
    1 1 hq rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hx : x ≠ 0 := L.pow.ne_zero _ _ hm
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hX.2, hQ.2, one_mul]
  field_simp
  ring

theorem rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion with
  id := "integration.rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:95"
  offCutComplex := []
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.conditions
      rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.body rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.result rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions, rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "q" = q, env "d" = d, env "e" = e at *
  have hm : P.powDefined x m := by tauto
  have hq : P.powDefined (d + e * x ^ 2) q := by tauto
  have hX := L.shift (v := x) (e := m + 2) (r := P.pow x m * x ^ 2)
    1 (2) hm rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hQ := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2))
    1 1 hq rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hx : x ≠ 0 := L.pow.ne_zero _ _ hm
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hX.2, hQ.2, one_mul]
  field_simp
  ring

theorem rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion with
  id := "integration.rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:104"
  offCutComplex := []
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.conditions
      rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.body rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.result rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions, rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "q" = q, env "d" = d, env "e" = e at *
  have hm : P.powDefined x m := by tauto
  have hq : P.powDefined (d + e * x ^ 2) q := by tauto
  have hX := L.shift (v := x) (e := m + 2) (r := P.pow x m * x ^ 2)
    1 (2) hm rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hQ := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2))
    1 1 hq rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hx : x ≠ 0 := L.pow.ne_zero _ _ hm
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hX.2, hQ.2, one_mul]
  field_simp
  ring

theorem rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
