module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules053To076
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.1.3.4 #85, with -a b^(-1) ≥ 0. -/
def rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:85"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"),
      (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 201243
  description := "RUBI 1.1.3.4 #85"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:85" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#85"

/-- The heads `rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.heads : List HeadSemantics := rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion.heads

theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.conditions rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.body rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.result rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, ⟨hs, hs0⟩, ha, hb, -, -, -, hab⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.rootDefined_of_nonneg _ hab
  have h4 := L.root_sq _ h3
  generalize I.root (-1 * a * b⁻¹) 2 = r at *
  generalize I.root (c + d * x ^ 4) 2 = X at *
  generalize I.ext.fn "s" [a, b] = s at *
  have h5 : a = -b * r ^ 2 := by rw [h4]; field_simp
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h2
  have e1 : a + b * x ^ 4 = -b * ((r + x ^ 2) * (r + -1 * x ^ 2)) := by linear_combination h5
  rw [e1] at h8
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h8)
  have e2 : s * r + s * x ^ 2 = s * (r + x ^ 2) := by ring
  have e3 : s * r + -1 * s * x ^ 2 = s * (r + -1 * x ^ 2) := by ring
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  rw [e1, e2, e3]
  refine ⟨⟨⟨⟨⟨⟨hs, hb, h3⟩, hs⟩, h1⟩, mul_ne_zero (mul_ne_zero hs0 h10) h9⟩,
    ⟨⟨⟨hs, hb, h3⟩, hs⟩, h1⟩, mul_ne_zero (mul_ne_zero hs0 h11) h9⟩, ⟨⟨hs, h2b⟩, hs, h2b⟩, ?_⟩
  generalize eA : r + x ^ 2 = A at *
  generalize eB : r + -1 * x ^ 2 = B at *
  field_simp
  subst eA eB
  ring


theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.heads rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.heads, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion.heads],
      fun E _ => rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.heads rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate.heads, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion.heads],
      fun E _ => rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionNondegenerate_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
