module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear
import Mathlib.Data.String.Basic
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # A quadratic-binomial recurrence with an arbitrary defined constant power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem shift_quadratic_power [CharZero 𝕜] (L : InterpretationLaws I P) {q p : 𝕜}
    (h : P.powDefined q p) :
    (P.powDefined q (p + 1) ∧ P.pow q (p + 1) = P.pow q p * q) ∧
      P.pow q (p + 1 + -1) = P.pow q p := by
  refine ⟨L.shift (v := q) (e := p + 1) (r := P.pow q p * q) 1 1 h rfl
    (by push_cast; ring) (by simp), ?_⟩
  congr 1
  ring

/-- Replace the integer test with definedness of the power that occurs in the coefficient. -/
def rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient : CalculusRule := { rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:69"
  conditions := [.ne (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0),
    .ne (.var "c") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.conditions rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.body rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.result rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient, rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨hd, _⟩, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  obtain ⟨hp3, hp4⟩ := shift_quadratic_power L H5
  simp only [hp3.2, hp4, and_true]
  refine ⟨⟨⟨H4, hd⟩, H5⟩, ⟨⟨hd, hp3.1⟩, mul_ne_zero (mul_ne_zero (by norm_num) H2) H3⟩, ?_⟩
  field_simp
  ring

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient_holds_real : rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.HoldsOffAllCuts .complex := rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient_holds_of_laws InterpretationLaws.complex

open OSR.Calculus in
/-- `rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficientWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.withConstantsOffCut with id := "integration.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficientWithConstantsOffCut" }

/-- The heads of `rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficientWithConstantsOffCut`. -/
noncomputable def rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficientWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficientWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficientWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficientWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient_holds_off_all_cuts


def coefficientQuadraticBinomial : Expr :=
  .app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))

/-- At order one, simplify the coefficient to `e` before evaluating it, even at `d = 0`. -/
def rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder : CalculusRule := { rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:69"
  result := .app2 .add (.app2 .mul (.app2 .mul (.var "e")
    (.pow coefficientQuadraticBinomial (.app2 .add (.var "p") (.int 1))))
    (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.var "d") (.pow coefficientQuadraticBinomial (.var "p")))]
  conditions := [.eq (.var "m") (.int 1), .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.conditions rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.body rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.result rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder, rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction, coefficientQuadraticBinomial, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨rfl, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  obtain ⟨hp3, hp4⟩ := shift_quadratic_power L H5
  have hU := L.pow.pow_int (d + e*x) 1
  simp only [Int.cast_one, zpow_one] at hU
  rw [hU]
  simp only [hp3.2, hp4, and_true]
  refine ⟨H5, ⟨hp3.1, mul_ne_zero (mul_ne_zero (by norm_num) H2) H3⟩, ?_⟩
  field_simp
  ring

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder_holds_real : rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder_holds_complex : rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℝ := (fun k => if k = "p" then 1 / 2 else if k = "d" then 2 else if k = "m" then 1 / 2 else 1)
    (∀ c ∈ rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real env rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.body := by
  norm_num [rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient, rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero]

example :
    let env : String → ℂ := (fun k => if k = "p" then 1 / 2 else if k = "d" then 2 else if k = "m" then 1 / 2 else 1)
    (∀ c ∈ rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex env rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient.body := by
  norm_num [rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionDefinedCoefficient, rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

example :
    let env : String → ℝ := (fun k => if k = "p" then 1 / 2 else if k = "d" then 0 else if k = "m" then 1 else 1)
    (∀ c ∈ rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real env rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.body := by
  norm_num [rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder, rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_natCast, Real.rpow_ne_zero]

example :
    let env : String → ℂ := (fun k => if k = "p" then 1 / 2 else if k = "d" then 0 else if k = "m" then 1 else 1)
    (∀ c ∈ rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex env rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder.body := by
  norm_num [rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReductionAtUnitOrder, rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
