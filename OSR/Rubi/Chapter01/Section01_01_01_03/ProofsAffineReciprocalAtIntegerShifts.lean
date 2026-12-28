module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules005To017AndVersion4_16Rules005To016
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Splitting one affine power in a reciprocal integral

An integer shift can be split off a source-defined power without imposing a sign or
integrality test on either source exponent. None of the slopes is used as a divisor.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift : CalculusRule :=
  { rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting with
    id := "integration.rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:17"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")]))] }

def rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.conditions rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.body rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.result rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift, rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨hk0, k, hk⟩, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have p1 := L.shift (e := p + -1 * (k : 𝕜)) 1 (-k) h2 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [hk, p1.2, p2.2]
  refine ⟨⟨⟨hk0, p1.1⟩, ⟨h1, hk0, p2.1⟩, h3⟩, ?_⟩
  have h5 := zpow_ne_zero k h4
  rw [zpow_one, zpow_neg]
  field_simp

theorem rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.heads rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.heads], fun E _ =>
    rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.body := by
  norm_num [rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift, rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.heads rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift .complex :=
  .of_off_all_cuts (by decide) <| ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.heads], fun E _ =>
    rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.body := by
  norm_num [rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift, rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    Function.update, Complex.mem_slitPlane_iff]

def rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting with
    id := "integration.rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:16"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")]))] }

def rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.heads rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift .real :=
  rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_real

theorem rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.body := by
  norm_num [rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift, rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.heads rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift .complex :=
  rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_holds_complex

theorem rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift.body := by
  norm_num [rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewritingAtAnyIntegerShift, rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    Function.update, Complex.mem_slitPlane_iff]

end OSR.Rubi
