module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules029To050WithProductsOfHyperbolicFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Products with tanh in exponential coordinates -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem tanh_exponential [CharZero 𝕜] (L : InterpretationLaws I P)
    (v : 𝕜) (h : I.fnDefined .tanh v) :
    1 + I.exp (2 * v) ≠ 0 ∧ I.fn .tanh v = 1 - 2 * (1 + I.exp (2 * v))⁻¹ := by
  have hc := L.fn.tanh_ne v h
  have he := L.fn.exp_ne v
  have eq : 1 + I.exp (2 * v) = 2 * I.exp v * I.fn .cosh v := by
    rw [two_mul v, L.fn.exp_add, L.fn.cosh_exp]
    generalize I.exp v = E at *
    field_simp
    ring
  have hD : 1 + I.exp (2 * v) ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero he) hc
  refine ⟨hD, ?_⟩
  rw [L.fn.tanh_eq, eq, L.fn.sinh_exp, L.fn.cosh_exp]
  rw [L.fn.cosh_exp] at hc
  rw [two_mul v, L.fn.exp_add] at hD
  generalize I.exp v = E at *
  have hD' : 1 + E ^ 2 ≠ 0 := by simpa [pow_two] using hD
  field_simp [hD']
  ring_nf

  field_simp [hD']
  ring

/-- The exponential product identity does not compare the affine slopes. -/
def rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest : CalculusRule := { rubi06_07_09Rule045SinhTimesTanhRewriting with
  id := "integration.rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest"
  conditions := [] }

private theorem rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest.conditions
      rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest.body rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest.result rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest, rubi06_07_09Rule045SinhTimesTanhRewriting, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_one_mul, zpow_neg, zpow_ofNat, pow_one,
    Int.reduceNeg, Int.reduceLT, forall_const, ite_true, two_ne_zero] at hF ⊢
  obtain ⟨hD, hc⟩ := tanh_exponential L (env "c" + env "d" * x) hF.2
  refine ⟨by simp [hD], ?_⟩
  rw [hc, L.fn.sinh_exp, L.fn.exp_neg]
  ring

theorem rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest_holds_real :
    rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest.HoldsForAllExponents .real :=
  rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest_holds_of_laws .real

theorem rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest_holds_complex :
    rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule045SinhTimesTanhRewritingWithoutSlopeTest_holds_of_laws .complex

/-- The exponential product identity does not compare the affine slopes. -/
def rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest : CalculusRule := { rubi06_07_09Rule048CoshTimesTanhRewriting with
  id := "integration.rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest"
  conditions := [] }

private theorem rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest.conditions
      rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest.body rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest.result rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest, rubi06_07_09Rule048CoshTimesTanhRewriting, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_one_mul, zpow_neg, zpow_ofNat, pow_one,
    Int.reduceNeg, Int.reduceLT, forall_const, ite_true, two_ne_zero] at hF ⊢
  obtain ⟨hD, hc⟩ := tanh_exponential L (env "c" + env "d" * x) hF.2
  refine ⟨by simp [hD], ?_⟩
  rw [hc, L.fn.cosh_exp, L.fn.exp_neg]
  ring

theorem rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest_holds_real :
    rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest.HoldsForAllExponents .real :=
  rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest_holds_of_laws .real

theorem rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest_holds_complex :
    rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule048CoshTimesTanhRewritingWithoutSlopeTest_holds_of_laws .complex

end OSR.Rubi
