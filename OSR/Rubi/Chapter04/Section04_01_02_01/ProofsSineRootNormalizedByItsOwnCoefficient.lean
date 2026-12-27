module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRule084
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Transfer the modulus of `d`, a positive scale wherever the source has a value. -/
def rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot : CalculusRule :=
  let angle := Expr.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))
  let sine := Expr.app1 .sin angle
  let size := Expr.app1 .abs (.var "d")
  let first := Expr.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") sine)) (.int 2)
  let second := Expr.app2 .root (.app2 .mul (.app2 .mul (.var "d") (.pow size (.int (-1)))) sine) (.int 2)
  { rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting with
    id := "integration.rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot"
    conditions := []
    result := .app2 .mul (.pow (.app2 .root size (.int 2)) (.int (-1))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul first second) (.int (-1)))] }

/-- No additional heads are used. -/
def rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.heads : List HeadSemantics := []

private def rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootFactor : Expr := .pow (.app2 .root (.app1 .abs (.var "d")) (.int 2)) (.int (-1))

private def rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootIntegrand : Expr := (rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.integrals.head!).2

private theorem rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_constant_factor_and_integrand_values [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hA : ∀ b : 𝕜, b ≠ 0 → I.fnDefined .abs b ∧ I.lt 0 (I.fn .abs b)) {env : String → 𝕜}
    {x : 𝕜} (hF : TermIsDefined I P (Function.update env "x" x) rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.body) :
    TermIsDefined I P (Function.update env "x" x) rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootIntegrand ∧
      TermIsDefined I P (Function.update env "x" x) rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootFactor ∧
      exprValue I P (Function.update env "x" x) rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootFactor =
        (I.root (I.fn .abs (env "d")) 2)⁻¹ ∧
      exprValue I P (Function.update env "x" x) rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootFactor *
        exprValue I P (Function.update env "x" x) rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootIntegrand =
          exprValue I P (Function.update env "x" x) rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.body := by
  simp only [rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot, rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting, List.head!, rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootFactor, rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootIntegrand, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have hr : I.rootDefined (env "d" * I.sin (env "e" + env "f" * x)) 2 := by tauto
  have h0 : I.root (env "a" + env "b" * I.sin (env "e" + env "f" * x)) 2 ≠ 0 ∧
      I.root (env "d" * I.sin (env "e" + env "f" * x)) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hd : env "d" ≠ 0 := fun h => (L.ne_zero_of_root_ne_zero hr h0.2) (by simp [h])
  obtain ⟨hA1, hA2⟩ := hA _ hd
  obtain ⟨hAr, hA3⟩ := L.root_of_pos _ hA2
  have e : env "d" * I.sin (env "e" + env "f" * x) = I.fn .abs (env "d") *
      (env "d" * (I.fn .abs (env "d"))⁻¹ * I.sin (env "e" + env "f" * x)) := by field_simp
  obtain ⟨t1, t2⟩ := L.root_mul_eq_root_mul_root _ _ hA2 (e ▸ hr)
  rw [← e] at t2
  have t3 := right_ne_zero_of_mul (t2 ▸ h0.2)
  refine ⟨?_, ⟨⟨hA1, hAr⟩, L.root_ne_zero hAr hA3⟩, ?_⟩
  · simp only [mul_eq_zero, not_or]
    tauto
  · rw [t2]
    simp only [mul_inv]
    ring

theorem rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hA : ∀ b : 𝕜, b ≠ 0 → I.fnDefined .abs b ∧ I.lt 0 (I.fn .abs b)) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.conditions rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.body rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.result rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.integrals :=
  L.reduction_holds_of_constant_quotient (n := "I1") (C := rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootFactor) (H := rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRootIntegrand) ⟨by decide, by decide⟩
    (fun _ _ _ hF =>
      have h := rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_constant_factor_and_integrand_values L hA hF
      ⟨⟨h.1, trivial⟩, h.2.1, h.2.2.2⟩)
    fun _ _ _ _ hx hy =>
      (rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_constant_factor_and_integrand_values L hA hx).2.2.1.trans (rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_constant_factor_and_integrand_values L hA hy).2.2.1.symm

theorem rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.heads rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.heads], fun E _ =>
    rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) fun _ h => ⟨trivial, abs_pos.2 h⟩⟩

theorem rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.heads rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.heads], fun E _ =>
    rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) fun _ h => ⟨trivial, rfl, rfl, norm_pos_iff.2 h⟩⟩

/-- The first sine coefficient can be zero. -/
theorem rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot_instance :
    let env : String → ℝ := fun k => if k = "e" then Real.pi / 2 else if k = "b" ∨ k = "f" then 0 else 1
    AllConditionsHold .real .real env rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.conditions ∧ TermIsDefined .real .real env rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot.body := by
  norm_num [rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNormalizedSecondRoot, rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting, AllConditionsHold, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, intValue?_eq_some_iff, PowerExtension.real, Function.update]

end

end OSR.Rubi
