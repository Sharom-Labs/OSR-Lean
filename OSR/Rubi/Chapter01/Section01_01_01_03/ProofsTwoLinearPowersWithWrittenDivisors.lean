module
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules007To072AndUnreleasedRule073AndVersion4_16Rules007To010OfTwoLinearPowers
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Two affine powers with only the written divisors

The identity only divides by the second affine slope, the determinant
of the two power bases, and the shifted exponent. The residual
integrand remains part of the reduction chart.
-/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The reduction with only the nonzero factors of its written denominator. -/
def rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate with
    id := "integration.rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:7"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.var "p")
      (.int 1)) (.int 0)] }

/-- The reduction with only the nonzero factors of its written denominator. -/
def rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate with
    id := "integration.rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:7"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0),
    .ne (.app2 .add
      (.var "p") (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads : List HeadSemantics := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.heads

private theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.conditions rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.body
        rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.result rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H4) (H6)) (H5)⟩,
      mul_ne_zero (mul_ne_zero (H4) (H6)) (H5)⟩, ?_⟩
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * f + -1 * d * e = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.heads, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction], fun E _ =>
    rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.heads, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction], fun E _ =>
    rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.heads

private theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.conditions rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.body
        rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.result rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H4) (H6)) (H5)⟩,
      mul_ne_zero (mul_ne_zero (H4) (H6)) (H5)⟩, ?_⟩
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * f + -1 * d * e = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.heads, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction], fun E _ =>
    rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.heads, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.heads, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction], fun E _ =>
    rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the old selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "n" ∨ key = "d" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.conditions := by
  norm_num [rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq,
    List.cons_append, List.nil_append]

/-- A defined input outside the old selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "n" ∨ key = "d" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.conditions := by
  norm_num [rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq,
    List.cons_append, List.nil_append]

end OSR.Rubi
