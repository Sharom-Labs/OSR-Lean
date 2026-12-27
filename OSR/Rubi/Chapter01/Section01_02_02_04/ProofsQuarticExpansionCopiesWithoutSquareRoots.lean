module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules062To063OfXPowerAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules064To066OfXPowerAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules067To068OfXPowerAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules069To071OfXPowerAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules072To073OfXPowerAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules074To075OfXPowerAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules076To077OfXPowerAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules039To076
import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWeightedQuarticScaleExpansions
import OSR.Toolkit.DefinedCondition

@[expose] public noncomputable section

/-! # Quartic expansions with the quartic itself as the common scale -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale"
    description := "Quartic expansion without a square root or an order test"
    conditions := [.defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), .defined (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))]
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

theorem rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.conditions rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.body rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.result rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale, rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg_one,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hx, hq⟩, hD⟩ := hF
  obtain ⟨⟨he, hA⟩, hB, hE⟩ := hv
  generalize a + b * x ^ 2 + c * x ^ 4 = Q at *
  generalize c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = R at *
  generalize -1 * d * e⁻¹ = A at *
  generalize d + e * x ^ 2 = S at *
  obtain ⟨hq0, hSQ, hWQ⟩ := weighted_quartic_scale_ne_zero L hq hD
  have hX := L.pow_ne hx
  have hW := L.pow_ne hq
  have hα := L.pow_ne hA
  have hβ := L.pow_ne hB
  have hε := L.pow_ne hE
  have hq' := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 1 hq rfl
    (by push_cast; ring) (by simp only [zpow_one, pow_one, zpow_ofNat])
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hq'.2]
  generalize P.pow A (m * 2⁻¹) = α at *
  generalize P.pow R (p + 1 * 2⁻¹) = β at *
  generalize P.pow e (2 * p + 1) = ε at *
  generalize P.pow x m = X at *
  generalize P.pow Q p = W at *
  field_simp
  ring

def rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale with
    id := "integration.rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale"
    legacyId := rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.legacyId }

def rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_real :
    rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_real :
    rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule063XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale"
    description := "Quartic expansion without a square root or an order test"
    conditions := [.defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), .defined (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))]
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.conditions rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.body rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.result rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale, rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg_one,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hx, hq⟩, hD⟩ := hF
  obtain ⟨⟨he, hA⟩, hB, hE⟩ := hv
  generalize a + c * x ^ 4 = Q at *
  generalize c * d ^ 2 + a * e ^ 2 = R at *
  generalize -1 * d * e⁻¹ = A at *
  generalize d + e * x ^ 2 = S at *
  obtain ⟨hq0, hSQ, hWQ⟩ := weighted_quartic_scale_ne_zero L hq hD
  have hX := L.pow_ne hx
  have hW := L.pow_ne hq
  have hα := L.pow_ne hA
  have hβ := L.pow_ne hB
  have hε := L.pow_ne hE
  have hq' := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 1 hq rfl
    (by push_cast; ring) (by simp only [zpow_one, pow_one, zpow_ofNat])
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hq'.2]
  generalize P.pow A (m * 2⁻¹) = α at *
  generalize P.pow R (p + 1 * 2⁻¹) = β at *
  generalize P.pow e (2 * p + 1) = ε at *
  generalize P.pow x m = X at *
  generalize P.pow Q p = W at *
  field_simp
  ring

def rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale with
    id := "integration.rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale"
    legacyId := rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.legacyId }

def rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_real :
    rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_real :
    rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale"
    description := "Quartic expansion without a square root or an order test"
    conditions := [.defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), .defined (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))]
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

theorem rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.conditions rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.body rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.result rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale, rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg_one,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hx, hq⟩, hD⟩ := hF
  obtain ⟨⟨he, hA⟩, hB, hE⟩ := hv
  generalize a + b * x ^ 2 + c * x ^ 4 = Q at *
  generalize c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = R at *
  generalize -1 * d * e⁻¹ = A at *
  generalize d + e * x ^ 2 = S at *
  obtain ⟨hq0, hSQ, hWQ⟩ := weighted_quartic_scale_ne_zero L hq hD
  have hX := L.pow_ne hx
  have hW := L.pow_ne hq
  have hα := L.pow_ne hA
  have hβ := L.pow_ne hB
  have hε := L.pow_ne hE
  have hq' := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 1 hq rfl
    (by push_cast; ring) (by simp only [zpow_one, pow_one, zpow_ofNat])
  have hA' := L.pow_neg_eq_inv_pow hA (e := -1 * m * (2 : 𝕜)⁻¹) (by ring)
  have hx' := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hq'.2, hA'.2, hx'.2]
  generalize P.pow A (m * 2⁻¹) = α at *
  generalize P.pow R (p + 1 * 2⁻¹) = β at *
  generalize P.pow e (2 * p + 1) = ε at *
  generalize P.pow x m = X at *
  generalize P.pow Q p = W at *
  field_simp
  ring

def rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale with
    id := "integration.rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale"
    legacyId := rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.legacyId }

def rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_real :
    rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_real :
    rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule067XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale"
    description := "Quartic expansion without a square root or an order test"
    conditions := [.defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), .defined (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))]
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

theorem rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.conditions rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.body rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.result rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale, rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg_one,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hx, hq⟩, hD⟩ := hF
  obtain ⟨⟨he, hA⟩, hB, hE⟩ := hv
  generalize a + c * x ^ 4 = Q at *
  generalize c * d ^ 2 + a * e ^ 2 = R at *
  generalize -1 * d * e⁻¹ = A at *
  generalize d + e * x ^ 2 = S at *
  obtain ⟨hq0, hSQ, hWQ⟩ := weighted_quartic_scale_ne_zero L hq hD
  have hX := L.pow_ne hx
  have hW := L.pow_ne hq
  have hα := L.pow_ne hA
  have hβ := L.pow_ne hB
  have hε := L.pow_ne hE
  have hq' := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 1 hq rfl
    (by push_cast; ring) (by simp only [zpow_one, pow_one, zpow_ofNat])
  have hA' := L.pow_neg_eq_inv_pow hA (e := -1 * m * (2 : 𝕜)⁻¹) (by ring)
  have hx' := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hq'.2, hA'.2, hx'.2]
  generalize P.pow A (m * 2⁻¹) = α at *
  generalize P.pow R (p + 1 * 2⁻¹) = β at *
  generalize P.pow e (2 * p + 1) = ε at *
  generalize P.pow x m = X at *
  generalize P.pow Q p = W at *
  field_simp
  ring

def rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale with
    id := "integration.rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale"
    legacyId := rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.legacyId }

def rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_real :
    rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_real :
    rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule068XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale"
    description := "Quartic expansion without a square root or an order test"
    conditions := [.defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), .defined (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))]
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

theorem rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.conditions rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.body rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.result rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale, rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg_one,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hx, hq⟩, hD⟩ := hF
  obtain ⟨⟨he, hA⟩, hB, hE⟩ := hv
  generalize a + b * x ^ 2 + c * x ^ 4 = Q at *
  generalize c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = R at *
  generalize -1 * d * e⁻¹ = A at *
  generalize d + e * x ^ 2 = S at *
  obtain ⟨hq0, hSQ, hWQ⟩ := weighted_quartic_scale_ne_zero L hq hD
  have hX := L.pow_ne hx
  have hW := L.pow_ne hq
  have hα := L.pow_ne hA
  have hβ := L.pow_ne hB
  have hε := L.pow_ne hE
  have hq' := L.shift (v := Q) (e := -1 * p + -1) (r := (P.pow Q p)⁻¹ * Q⁻¹) (-1) (-1) hq rfl
    (by push_cast; ring) (by simp only [zpow_neg_one, zpow_neg, zpow_ofNat, pow_one])
  have hB' := L.pow_neg_eq_inv_pow hB (e := -1 * p + -1 * 1 * (2 : 𝕜)⁻¹) (by ring)
  have hE' := L.pow_neg_eq_inv_pow hE (e := -2 * p + -1 * 1) (by ring)
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hq'.2, hB'.2, hE'.2]
  generalize P.pow A (m * 2⁻¹) = α at *
  generalize P.pow R (p + 1 * 2⁻¹) = β at *
  generalize P.pow e (2 * p + 1) = ε at *
  generalize P.pow x m = X at *
  generalize P.pow Q p = W at *
  field_simp
  ring

def rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale with
    id := "integration.rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale"
    legacyId := rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.legacyId }

def rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_real :
    rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_real :
    rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule071XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale"
    description := "Quartic expansion without a square root or an order test"
    conditions := [.defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), .defined (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))]
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

theorem rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.conditions rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.body rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.result rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale, rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg_one,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hx, hq⟩, hD⟩ := hF
  obtain ⟨⟨he, hA⟩, hB, hE⟩ := hv
  generalize a + c * x ^ 4 = Q at *
  generalize c * d ^ 2 + a * e ^ 2 = R at *
  generalize -1 * d * e⁻¹ = A at *
  generalize d + e * x ^ 2 = S at *
  obtain ⟨hq0, hSQ, hWQ⟩ := weighted_quartic_scale_ne_zero L hq hD
  have hX := L.pow_ne hx
  have hW := L.pow_ne hq
  have hα := L.pow_ne hA
  have hβ := L.pow_ne hB
  have hε := L.pow_ne hE
  have hq' := L.shift (v := Q) (e := -1 * p + -1) (r := (P.pow Q p)⁻¹ * Q⁻¹) (-1) (-1) hq rfl
    (by push_cast; ring) (by simp only [zpow_neg_one, zpow_neg, zpow_ofNat, pow_one])
  have hB' := L.pow_neg_eq_inv_pow hB (e := -1 * p + -1 * 1 * (2 : 𝕜)⁻¹) (by ring)
  have hE' := L.pow_neg_eq_inv_pow hE (e := -2 * p + -1 * 1) (by ring)
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hq'.2, hB'.2, hE'.2]
  generalize P.pow A (m * 2⁻¹) = α at *
  generalize P.pow R (p + 1 * 2⁻¹) = β at *
  generalize P.pow e (2 * p + 1) = ε at *
  generalize P.pow x m = X at *
  generalize P.pow Q p = W at *
  field_simp
  ring

def rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale with
    id := "integration.rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale"
    legacyId := rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.legacyId }

def rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_real :
    rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_real :
    rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule072XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale"
    description := "Quartic expansion without a square root or an order test"
    conditions := [.defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), .defined (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))]
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

theorem rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.conditions rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.body rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.result rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale, rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg_one,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hx, hq⟩, hD⟩ := hF
  obtain ⟨⟨he, hA⟩, hB, hE⟩ := hv
  generalize a + b * x ^ 2 + c * x ^ 4 = Q at *
  generalize c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = R at *
  generalize -1 * d * e⁻¹ = A at *
  generalize d + e * x ^ 2 = S at *
  obtain ⟨hq0, hSQ, hWQ⟩ := weighted_quartic_scale_ne_zero L hq hD
  have hX := L.pow_ne hx
  have hW := L.pow_ne hq
  have hα := L.pow_ne hA
  have hβ := L.pow_ne hB
  have hε := L.pow_ne hE
  have hq' := L.shift (v := Q) (e := -1 * p + -1) (r := (P.pow Q p)⁻¹ * Q⁻¹) (-1) (-1) hq rfl
    (by push_cast; ring) (by simp only [zpow_neg_one, zpow_neg, zpow_ofNat, pow_one])
  have hB' := L.pow_neg_eq_inv_pow hB (e := -1 * p + -1 * 1 * (2 : 𝕜)⁻¹) (by ring)
  have hE' := L.pow_neg_eq_inv_pow hE (e := -2 * p + -1 * 1) (by ring)
  have hA' := L.pow_neg_eq_inv_pow hA (e := -1 * m * (2 : 𝕜)⁻¹) (by ring)
  have hx' := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hq'.2, hB'.2, hE'.2, hA'.2, hx'.2]
  generalize P.pow A (m * 2⁻¹) = α at *
  generalize P.pow R (p + 1 * 2⁻¹) = β at *
  generalize P.pow e (2 * p + 1) = ε at *
  generalize P.pow x m = X at *
  generalize P.pow Q p = W at *
  field_simp
  ring

def rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale with
    id := "integration.rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale"
    legacyId := rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.legacyId }

def rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_real :
    rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_real :
    rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule075XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale"
    description := "Quartic expansion without a square root or an order test"
    conditions := [.defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), .defined (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))]
    integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.app2 .mul (.int (-1)) (.var "p")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))] }

theorem rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.conditions rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.body rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.result rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale, rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficients, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg_one,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hx, hq⟩, hD⟩ := hF
  obtain ⟨⟨he, hA⟩, hB, hE⟩ := hv
  generalize a + c * x ^ 4 = Q at *
  generalize c * d ^ 2 + a * e ^ 2 = R at *
  generalize -1 * d * e⁻¹ = A at *
  generalize d + e * x ^ 2 = S at *
  obtain ⟨hq0, hSQ, hWQ⟩ := weighted_quartic_scale_ne_zero L hq hD
  have hX := L.pow_ne hx
  have hW := L.pow_ne hq
  have hα := L.pow_ne hA
  have hβ := L.pow_ne hB
  have hε := L.pow_ne hE
  have hq' := L.shift (v := Q) (e := -1 * p + -1) (r := (P.pow Q p)⁻¹ * Q⁻¹) (-1) (-1) hq rfl
    (by push_cast; ring) (by simp only [zpow_neg_one, zpow_neg, zpow_ofNat, pow_one])
  have hB' := L.pow_neg_eq_inv_pow hB (e := -1 * p + -1 * 1 * (2 : 𝕜)⁻¹) (by ring)
  have hE' := L.pow_neg_eq_inv_pow hE (e := -2 * p + -1 * 1) (by ring)
  have hA' := L.pow_neg_eq_inv_pow hA (e := -1 * m * (2 : 𝕜)⁻¹) (by ring)
  have hx' := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  refine ⟨by tauto, by tauto, ?_⟩
  simp only [hq'.2, hB'.2, hE'.2, hA'.2, hx'.2]
  generalize P.pow A (m * 2⁻¹) = α at *
  generalize P.pow R (p + 1 * 2⁻¹) = β at *
  generalize P.pow e (2 * p + 1) = ε at *
  generalize P.pow x m = X at *
  generalize P.pow Q p = W at *
  field_simp
  ring

def rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale : CalculusRule := { rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale with
    id := "integration.rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale"
    legacyId := rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.legacyId }

def rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_real :
    rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_real :
    rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale_holds_off_all_cuts :
    rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerateWithQuarticScale.heads], fun E _ =>
    rubi01_02_02_04Rule076XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAnyCoefficientsWithQuarticScale_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
