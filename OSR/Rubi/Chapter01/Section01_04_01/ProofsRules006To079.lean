module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To080
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.QuotientRoot
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_04_01Rule041XPowerTimesFunctionSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule041XPowerTimesFunctionSubstitution.x rubi01_04_01Rule041XPowerTimesFunctionSubstitution.conditions rubi01_04_01Rule041XPowerTimesFunctionSubstitution.body rubi01_04_01Rule041XPowerTimesFunctionSubstitution.result
      rubi01_04_01Rule041XPowerTimesFunctionSubstitution.integrals rubi01_04_01Rule041XPowerTimesFunctionSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.fn _ (.cons (.variable_of_root_substitution K r) .nil))

theorem rubi01_04_01Rule041XPowerTimesFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule041XPowerTimesFunctionSubstitution.heads rubi01_04_01Rule041XPowerTimesFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule041XPowerTimesFunctionSubstitution.heads, Heads.denominator], fun E hE => rubi01_04_01Rule041XPowerTimesFunctionSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule041XPowerTimesFunctionSubstitution.heads]) _ rfl)⟩

theorem rubi01_04_01Rule041XPowerTimesFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule041XPowerTimesFunctionSubstitution.heads rubi01_04_01Rule041XPowerTimesFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule041XPowerTimesFunctionSubstitution.heads, Heads.denominator], fun E hE => rubi01_04_01Rule041XPowerTimesFunctionSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule041XPowerTimesFunctionSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.conditions rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.body rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.result rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  exact ⟨H3, H4⟩

theorem rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.heads rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.heads], fun E _ => rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.heads rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated.heads], fun E _ => rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.conditions rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.body rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.result rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  exact ⟨H3, H4⟩

theorem rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.heads rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.heads], fun E _ => rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.heads rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated.heads], fun E _ => rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_04_01Rule007FunctionTimesLinearPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.conditions rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.body rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.result rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule007FunctionTimesLinearPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, ⟨k2, rfl⟩, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := (a + b * x) ^ (k1
      * k2)) (k1 * k2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2] at H6 ⊢
  have hz1 : ((a + b * x) ^ k1) ^ k2 = (a + b * x) ^ (k1 * k2) := by
    rw [← zpow_mul, show k1 * k2 = k1 * k2 by ring]
  have hp3 := L.pow_eq_of_zpow_eq (v := (a + b * x) ^ k1) (e := (k2 : 𝕜)) (r := (a + b * x) ^ (k1
      * k2)) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (hz1)
  simp only [hp3.2, and_true]
  exact ⟨H4, hp2.1⟩

theorem rubi01_04_01Rule007FunctionTimesLinearPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.heads rubi01_04_01Rule007FunctionTimesLinearPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.heads], fun E _ => rubi01_04_01Rule007FunctionTimesLinearPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule007FunctionTimesLinearPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.heads rubi01_04_01Rule007FunctionTimesLinearPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule007FunctionTimesLinearPowerRewriting.heads], fun E _ => rubi01_04_01Rule007FunctionTimesLinearPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.conditions rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.body rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.result rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "r" = r, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1⟩ := hc
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H2)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := x ^ (k1 * k2)) (k1
      * k2) ((L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2] at H4 ⊢
  have hz1 : (x ^ k2) ^ k1 = x ^ (k1 * k2) := by
    rw [← zpow_mul, show k2 * k1 = k1 * k2 by ring]
  have hn1 : I.ext.fn "Px" [x] ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination x ^ k2 * h)
  have hp3 := L.pow_eq_of_zpow_eq (v := x ^ k2 * I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := x ^ (k1 * k2)
      * I.ext.fn "Px" [x] ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (by
      rw [show x ^ k2 * I.ext.fn "Px" [x] = x ^ k2 * I.ext.fn "Px" [x] by ring, mul_zpow, hz1])
  have hp4 := L.pow_eq_of_zpow_eq (v := I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "Px" [x] ^ k1) k1 (hn1)
      (by ring) (rfl)
  simp only [hp3.2, hp4.2, and_true]
  exact ⟨⟨hp2.1, H3, hp4.1⟩, H5⟩

theorem rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.conditions rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.body rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.result rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, ⟨k2, rfl⟩, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := (a + b
      * x ^ 2) ^ (k1 * k2)) (k1 * k2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2] at H6 ⊢
  have hz1 : ((a + b * x ^ 2) ^ k1) ^ k2 = (a + b * x ^ 2) ^ (k1 * k2) := by
    rw [← zpow_mul, show k1 * k2 = k1 * k2 by ring]
  have hp3 := L.pow_eq_of_zpow_eq (v := (a + b * x ^ 2) ^ k1) (e := (k2 : 𝕜)) (r := (a + b * x ^ 2) ^ (k1
      * k2)) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (hz1)
  simp only [hp3.2, and_true]
  exact ⟨H4, hp2.1⟩

theorem rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.heads rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.heads rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

/-! Roots of a quotient of linear terms -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The root of a quotient, times a power of a polynomial. -/
theorem rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.x rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.conditions rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.body rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.result
      rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.integrals rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 11) rfl)).2.2
    simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  have hn : env "n" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))
  obtain ⟨z, hz⟩ := exists_int_eq_of_int_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  replace hz : (env "n")⁻¹ = z := by
    simpa only [evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, Int.cast_one, one_mul] using hz
  refine ⟨q, (env "n")⁻¹, hq, he, hE, fun E hE' => ?_, fun v hF => ?_⟩
  · obtain ⟨d, h⟩ := quotientFactor_eval (P := P) (A := E) D ((hE' "p" (by decide) (by decide)).trans hq)
    have hn' := hE' "n" (by decide) (by decide)
    refine ⟨⟨d, definedWithPowers_inv _ trivial (by rwa [evalWithPowers_var, hn'])⟩, ?_⟩
    rw [evalWithPowers_mul, h, evalWithPowers_inv K, evalWithPowers_var, hn', hE' "e" (by decide) (by decide),
      hE' "a" (by decide) (by decide), hE' "b" (by decide) (by decide),
      hE' "c" (by decide) (by decide), hE' "d" (by decide) (by decide)]
  have hv : P.powDefined v (env "n") := by
    simpa [Expr.closed, evalWithPowers] using hF.2.1.1.2.2.2.2.2
  have hv₀ := K.ne_zero _ _ hv
  have hv₁ : P.powDefined v (env "n" - 1) := K.defined_of_eq_add_int (-1) hv (by push_cast; ring)
  refine ⟨hF.2, P.pow v (env "n"), env "n" * P.pow v (env "n" - 1), by simp [evalWithPowers],
    A.ne_zero _ _ hv, by simpa [evalWithPowers] using K.hasStrictDerivAt hv,
    mul_ne_zero hn (A.ne_zero _ _ hv₁), fun B hB M hM h => ?_⟩
  have hn' : B "n" ≠ 0 := by rwa [hB "n" (by decide)]
  have hz' : (B "n")⁻¹ = z := by rwa [hB "n" (by decide)]
  obtain ⟨d₁, e₁⟩ := evalWithPowers_mul_inv_parameter_int (I := I) (P := P) K (A := B) (r := .int 1) (j := 1) hn' hz' trivial rfl
  obtain ⟨hs, ht⟩ := evalWithPowers_sub_one_and_add_one d₁ e₁
  have hU := evalWithPowers_root_quotient_eq_variable K A hn' hz' (by rwa [hB "n" (by decide)]) hM quotientNumerator quotientDenominator
    ⟨(h _ _ _ hs ht).1.1.1, (h _ _ _ hs ht).1.2.trans (by rw [hB "n" (by decide)])⟩
    ⟨(h _ _ _ hs ht).2.1.1.1, (h _ _ _ hs ht).2.1.2⟩
  have hu : EqualValues I P (Function.update env "x" v) B (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
      (.pow (.fn "u" (.args [_])) (.var "r")) :=
    .pow (.fn _ (.cons (fun _ => ⟨hU.1, hU.2.trans (by rw [evalWithPowers_var, Function.update_self])⟩) .nil))
      (.var ((hB "r" (by decide)).trans (Function.update_of_ne (by decide) _ _).symm)) (by decide)
  obtain ⟨d, e⟩ := hu hF.1
  refine ⟨_, _, _, _, hs, ht, ⟨(h _ _ _ hs ht).2.2, d⟩, rfl, ?_⟩
  rw [show rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.body = .app2 .mul
    (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
    (.pow (quotientBase (.pow (.var "x") (.var "n"))) (.var "p")) from rfl, root_zpow_mul_derivative_eq_zpow_sub_one K A hn hz hv, sub_self, zpow_zero, one_mul, evalWithPowers_mul, e, mul_comm]

theorem rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads]) _ rfl)⟩

theorem rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads]) _ rfl)⟩

/-- The root of a quotient, times `x ^ m` and a power of a polynomial. -/
theorem rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.x rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.conditions rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.body rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.result
      rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.integrals rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 13) rfl)).2.2
    simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  obtain ⟨m, hm⟩ := exists_int_eq_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hn : env "n" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 10) rfl))
  obtain ⟨z, hz⟩ := exists_int_eq_of_int_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  replace hz : (env "n")⁻¹ = z := by
    simpa only [evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, Int.cast_one, one_mul] using hz
  refine ⟨q, (env "n")⁻¹, hq, he, hE, fun E hE' => ?_, fun v hF => ?_⟩
  · obtain ⟨d, h⟩ := quotientFactor_eval (P := P) (A := E) D ((hE' "p" (by decide) (by decide)).trans hq)
    have hn' := hE' "n" (by decide) (by decide)
    refine ⟨⟨d, definedWithPowers_inv _ trivial (by rwa [evalWithPowers_var, hn'])⟩, ?_⟩
    rw [evalWithPowers_mul, h, evalWithPowers_inv K, evalWithPowers_var, hn', hE' "e" (by decide) (by decide),
      hE' "a" (by decide) (by decide), hE' "b" (by decide) (by decide),
      hE' "c" (by decide) (by decide), hE' "d" (by decide) (by decide)]
  have hv : P.powDefined v (env "n") := by
    simpa [Expr.closed, evalWithPowers] using hF.2.1.1.2.2.2.2.2
  have hv₀ := K.ne_zero _ _ hv
  have hv₁ : P.powDefined v (env "n" - 1) := K.defined_of_eq_add_int (-1) hv (by push_cast; ring)
  refine ⟨hF.2, P.pow v (env "n"), env "n" * P.pow v (env "n" - 1), by simp [evalWithPowers],
    A.ne_zero _ _ hv, by simpa [evalWithPowers] using K.hasStrictDerivAt hv,
    mul_ne_zero hn (A.ne_zero _ _ hv₁), fun B hB M hM h => ?_⟩
  have hn' : B "n" ≠ 0 := by rwa [hB "n" (by decide)]
  have hz' : (B "n")⁻¹ = z := by rwa [hB "n" (by decide)]
  obtain ⟨d₁, e₁⟩ := evalWithPowers_mul_inv_parameter_int (I := I) (P := P) K (A := B) (r := .app2 .add (.var "m") (.int 1)) (j := m + 1) hn' hz' ⟨trivial, trivial⟩ (by
    rw [evalWithPowers_add, evalWithPowers_var, hB "m" (by decide), hm, evalWithPowers_int]
    push_cast
    rfl)
  obtain ⟨hs, ht⟩ := evalWithPowers_sub_one_and_add_one d₁ e₁
  have hU := evalWithPowers_root_quotient_eq_variable K A hn' hz' (by rwa [hB "n" (by decide)]) hM quotientNumerator quotientDenominator
    ⟨(h _ _ _ hs ht).1.1.1, (h _ _ _ hs ht).1.2.trans (by rw [hB "n" (by decide)])⟩
    ⟨(h _ _ _ hs ht).2.1.1.1, (h _ _ _ hs ht).2.1.2⟩
  have hu : EqualValues I P (Function.update env "x" v) B (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
      (.pow (.fn "u" (.args [_])) (.var "r")) :=
    .pow (.fn _ (.cons (fun _ => ⟨hU.1, hU.2.trans (by rw [evalWithPowers_var, Function.update_self])⟩) .nil))
      (.var ((hB "r" (by decide)).trans (Function.update_of_ne (by decide) _ _).symm)) (by decide)
  obtain ⟨d, e⟩ := hu hF.1.2
  refine ⟨_, _, _, _, hs, ht, ⟨(h _ _ _ hs ht).2.2, d⟩, rfl, ?_⟩
  have hx : evalWithPowers I P (Function.update env "x" v) (.pow (.var "x") (.var "m")) = v ^ m := by
    simp only [evalWithPowers, Function.update_self, Function.update_of_ne (show "m" ≠ "x" by decide), hm, K.pow_int]
  rw [show rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.body = .app2 .mul
    (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "u" (.args [.var "x"])) (.var "r")))
    (.pow (quotientBase (.pow (.var "x") (.var "n"))) (.var "p")) from rfl, root_zpow_mul_derivative_eq_zpow_sub_one K A hn hz hv, add_sub_cancel_right, evalWithPowers_mul, evalWithPowers_mul, e, hx]
  ring

theorem rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads]) _ rfl)⟩

theorem rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads]) _ rfl)⟩

end

end OSR.Rubi
