module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules107To126WithSqrtOfQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rewrite affine powers on the source domain without a second branch choice -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A reciprocal in the value of a power does not invert its base. -/
private theorem invert_order [CharZero 𝕜] (L : InterpretationLaws I P) {u n : 𝕜}
    (h : P.powDefined u n) : P.powDefined u (-1 * n) ∧ P.pow u (-1 * n) = (P.pow u n)⁻¹ := by
  rw [neg_one_mul]
  exact ⟨L.pow_neg_defined h, L.pow_neg h⟩

/-- Rewrite the affine power without introducing additional zeros or a new root domain. -/
def rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase : CalculusRule :=
  { rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:172"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
      (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.var "n"))) (.int (-1))))]
    conditions := [] }

theorem rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.conditions
      rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.body rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.result rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase, rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n,
    env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨hX, hL⟩, hQ⟩ := hF
  have h := invert_order L hL
  refine ⟨⟨⟨hX, hQ⟩, h.1, L.pow_ne h.1⟩, ?_⟩
  rw [h.2, inv_inv]
  ring


theorem rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_real :
    rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then -2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.body := by
  norm_num [rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase, rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_complex :
    rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then -2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.body := by
  norm_num [rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase, rubi01_01_02_08Rule110XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Rewrite the affine power without introducing additional zeros or a new root domain. -/
def rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase : CalculusRule :=
  { rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:187"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
      (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
    conditions := [] }

theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.conditions
      rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.body rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.result rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase, rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n,
    env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨hX, hL⟩, hQ⟩ := hF
  have hz := L.pow.ne_zero _ _ hL
  refine ⟨⟨⟨hX, hQ⟩, L.pow.defined_add_one hL, hz⟩, ?_⟩
  rw [L.pow_add_one hz]
  generalize c + d * x = U at *

  field_simp



theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_real :
    rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "c" then -2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.body := by
  norm_num [rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase, rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_complex :
    rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "c" then -2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase.body := by
  norm_num [rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithSameBase, rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
