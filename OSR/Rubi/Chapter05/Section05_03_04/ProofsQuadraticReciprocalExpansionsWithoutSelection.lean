module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules053To068WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Statements
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Quadratic reciprocal expansions with arbitrary inverse-tangent weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion with
  id := "integration.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:53"
  offCutComplex := []
  conditions := [.ne (.var "e") (.int 0)] }

def rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "d" = d, env "e" = e at *
  have hm : P.powDefined (f * x) m := by tauto
  have hX := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹)
    1 (-2) hm rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hfx : f * x ≠ 0 := L.pow.ne_zero _ _ hm
  have hf := left_ne_zero_of_mul hfx
  have hx := right_ne_zero_of_mul hfx
  have hQ : d + e * x ^ 2 ≠ 0 := by tauto
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hX.2, one_mul]
  field_simp
  ring

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy with
  id := "integration.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:45"
  offCutComplex := []
  conditions := [.ne (.var "e") (.int 0)] }

def rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.conditions
      rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.body rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.result rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "d" = d, env "e" = e at *
  have hm : P.powDefined (f * x) m := by tauto
  have hX := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹)
    1 (-2) hm rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hfx : f * x ≠ 0 := L.pow.ne_zero _ _ hm
  have hf := left_ne_zero_of_mul hfx
  have hx := right_ne_zero_of_mul hfx
  have hQ : d + e * x ^ 2 ≠ 0 := by tauto
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hX.2, one_mul]
  field_simp
  ring

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.heads rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.heads rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion with
  id := "integration.rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:47"
  offCutComplex := []
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions, rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "d" = d, env "e" = e at *
  have hm : P.powDefined (f * x) m := by tauto
  have hX := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2)
    1 (2) hm rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hfx : f * x ≠ 0 := L.pow.ne_zero _ _ hm
  have hf := left_ne_zero_of_mul hfx
  have hx := right_ne_zero_of_mul hfx
  have hQ : d + e * x ^ 2 ≠ 0 := by tauto
  refine ⟨by tauto, ⟨hc, mul_ne_zero hc (pow_ne_zero 2 hf)⟩, ?_⟩
  simp only [hX.2, one_mul]
  generalize hQvalue : d + e * x ^ 2 = Q at hQ ⊢
  field_simp
  rw [← hQvalue]
  ring

theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion with
  id := "integration.rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:46"
  offCutComplex := []
  conditions := [.ne (.var "e") (.int 0)] }

def rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions, rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "d" = d, env "e" = e at *
  have hm : P.powDefined (f * x) m := by tauto
  have hX := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹)
    1 (-2) hm rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hfx : f * x ≠ 0 := L.pow.ne_zero _ _ hm
  have hf := left_ne_zero_of_mul hfx
  have hx := right_ne_zero_of_mul hfx
  have hQ : d + e * x ^ 2 ≠ 0 := by tauto
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hX.2, one_mul]
  field_simp
  ring

theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion with
  id := "integration.rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:48"
  offCutComplex := []
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions, rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion, Toolkit.productExpression,
    Toolkit.sumExpression, Toolkit.powerExpression, Toolkit.arctangentExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "d" = d, env "e" = e at *
  have hm : P.powDefined (f * x) m := by tauto
  have hX := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2)
    1 (2) hm rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hfx : f * x ≠ 0 := L.pow.ne_zero _ _ hm
  have hf := left_ne_zero_of_mul hfx
  have hx := right_ne_zero_of_mul hfx
  have hQ : d + e * x ^ 2 ≠ 0 := by tauto
  refine ⟨by tauto, ⟨hc, mul_ne_zero hc (pow_ne_zero 2 hf)⟩, ?_⟩
  simp only [hX.2, one_mul]
  generalize hQvalue : d + e * x ^ 2 = Q at hQ ⊢
  field_simp
  rw [← hQvalue]
  ring

theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
