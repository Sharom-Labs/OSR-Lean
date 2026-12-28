module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules007To012AndUnreleasedRule015
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Linear root factors of a powered quadratic -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem root_factor_powers [CharZero 𝕜] (K : PowerDerivativeLaws I P) {l r c Q p : 𝕜}
    (h : l * r = c * Q) (hc : c ≠ 0) (hQ : P.powDefined Q p) (hp : ∃ j : ℤ, p = j) :
    P.powDefined l p ∧ P.powDefined r p ∧ P.powDefined c p ∧ P.pow c p ≠ 0 ∧
      P.pow Q p = P.pow l p * P.pow r p * (P.pow c p)⁻¹ := by
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.1 (h.symm ▸ mul_ne_zero hc (K.ne_zero _ _ hQ))
  refine ⟨K.int_defined _ _ hl, K.int_defined _ _ hr, K.int_defined _ _ hc, ?_, ?_⟩
  · rw [K.pow_int]
    exact zpow_ne_zero _ hc
  · rw [K.pow_int, K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, h, mul_zpow]
    field_simp [zpow_ne_zero j hc]

/-- The printed pair of linear factors needs the leading coefficient and a defined stationary root. -/
def rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot : CalculusRule := { rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients with
  id := "integration.rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:12"
  conditions := [.int (.var "p"),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))] }

noncomputable def rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.heads : List HeadSemantics := []

private def quadraticRadicand9 : Expr := .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))
private def chart9 := rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.withRootAsParameter quadraticRadicand9 "S"

private theorem root9_holds [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.conditions rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.body rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.result rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hQ := hF
  obtain ⟨hp, hc, -⟩ := hc
  have hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  have hs := L.root_sq _ hr
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = S at *
  have eq : (b * 2⁻¹ + -1 * S * 2⁻¹ + c * x) * (b * 2⁻¹ + S * 2⁻¹ + c * x) = c * (a + b * x + c * x ^ 2) := by
    linear_combination -(1 / 4) * hs
  obtain ⟨hl, hh, hd, hd0, he⟩ := root_factor_powers L.pow eq hc hQ hp
  refine ⟨⟨⟨hr, hl⟩, hr, hh⟩, ⟨hd, hd0⟩, ?_⟩
  rw [he]
  ring

private theorem chart9_holds [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" chart9.conditions chart9.body chart9.result chart9.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (config := {decide := true}) [chart9, quadraticRadicand9, CalculusRule.withRootAsParameter, CalculusRule.mapExpressions, Condition.replaceConstant, Expr.replaceConstant, List.map_cons, List.map_nil, rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc  hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hQ := hF
  generalize env "S" = S at *
  obtain ⟨hs, hp, hc, -⟩ := hc
  have eq : (b * 2⁻¹ + -(S * 2⁻¹) + c * x) * (b * 2⁻¹ + S * 2⁻¹ + c * x) = c * (a + b * x + c * x ^ 2) := by
    linear_combination -(1 / 4) * hs
  obtain ⟨hl, hh, hd, hd0, he⟩ := root_factor_powers L.pow eq hc hQ hp
  refine ⟨⟨hl, hh⟩, ⟨hd, hd0⟩, ?_⟩
  rw [he]
  ring

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.heads rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.heads],
    fun E _ => root9_holds (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.heads rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter quadraticRadicand9 "S" (by decide) ?_ ?_
  · intro E env hc
    simp [quadraticRadicand9, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, evalWithPowers]
  · exact ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot.heads],
      fun E _ => chart9_holds (InterpretationLaws.complexWithHeads E)⟩

/-- The printed pair of linear factors needs the leading coefficient and a defined stationary root. -/
def rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot : CalculusRule := { rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAnyCoefficients with
  id := "integration.rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:15"
  conditions := [.int (.var "p"),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))] }

noncomputable def rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot.heads : List HeadSemantics := []

theorem rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot.heads rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot .real :=
  rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot_holds_real

theorem rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot.heads rubi01_02_01_01UnreleasedRule015QuadraticPowerRewritingAtWrittenRoot .complex :=
  rubi01_02_01_01Rule012QuadraticPowerRewritingAtWrittenRoot_holds_complex

end OSR.Rubi
