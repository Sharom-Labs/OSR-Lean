module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi09_03Rule052FunctionOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule052FunctionOfLinearSubstitution.heads rubi09_03Rule052FunctionOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule052FunctionOfLinearSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_linear (PowerDerivativeLaws.realWithHeads E) "a" "b" rfl rfl (List.mem_of_getElem? (i := 0) rfl)⟩

theorem rubi09_03Rule052FunctionOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule052FunctionOfLinearSubstitution.heads rubi09_03Rule052FunctionOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule052FunctionOfLinearSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_linear (PowerDerivativeLaws.complexWithHeads E) "a" "b" rfl rfl (List.mem_of_getElem? (i := 0) rfl)⟩

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.x rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.conditions rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.body rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.result
      rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.integrals rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "k" (by decide) (fun _ hc => K.env_ne_zero_of_int_div_condition (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .mul_left_swapped (.fn _ (.cons .pow_eq_var_of_power_substitution .nil)) (.pow_of_power_substitution K A hv (hc _
    (List.mem_of_getElem? (i := 4) rfl)) hn)

theorem rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.heads rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.heads], fun E _ =>
    rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.heads rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.heads], fun E _ =>
    rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi09_03Rule055XPowerTimesFunctionSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi09_03Rule055XPowerTimesFunctionSubstitution.x rubi09_03Rule055XPowerTimesFunctionSubstitution.conditions rubi09_03Rule055XPowerTimesFunctionSubstitution.body rubi09_03Rule055XPowerTimesFunctionSubstitution.result
      rubi09_03Rule055XPowerTimesFunctionSubstitution.integrals rubi09_03Rule055XPowerTimesFunctionSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.fn _ (.cons (.variable_of_root_substitution K r) .nil))

theorem rubi09_03Rule055XPowerTimesFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule055XPowerTimesFunctionSubstitution.heads rubi09_03Rule055XPowerTimesFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule055XPowerTimesFunctionSubstitution.heads, Heads.denominator], fun E hE => rubi09_03Rule055XPowerTimesFunctionSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi09_03Rule055XPowerTimesFunctionSubstitution.heads]) _ rfl)⟩

theorem rubi09_03Rule055XPowerTimesFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule055XPowerTimesFunctionSubstitution.heads rubi09_03Rule055XPowerTimesFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule055XPowerTimesFunctionSubstitution.heads, Heads.denominator], fun E hE => rubi09_03Rule055XPowerTimesFunctionSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi09_03Rule055XPowerTimesFunctionSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_03Rule047FunctionOverBinomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule047FunctionOverBinomialUnevaluated.conditions rubi09_03Rule047FunctionOverBinomialUnevaluated.body rubi09_03Rule047FunctionOverBinomialUnevaluated.result rubi09_03Rule047FunctionOverBinomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_03Rule047FunctionOverBinomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  exact ⟨H3, H4, H5⟩

theorem rubi09_03Rule047FunctionOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule047FunctionOverBinomialUnevaluated.heads rubi09_03Rule047FunctionOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule047FunctionOverBinomialUnevaluated.heads], fun E _ => rubi09_03Rule047FunctionOverBinomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi09_03Rule047FunctionOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule047FunctionOverBinomialUnevaluated.heads rubi09_03Rule047FunctionOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule047FunctionOverBinomialUnevaluated.heads], fun E _ => rubi09_03Rule047FunctionOverBinomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi09_03Rule050FunctionOverTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule050FunctionOverTrinomialRewriting.conditions rubi09_03Rule050FunctionOverTrinomialRewriting.body rubi09_03Rule050FunctionOverTrinomialRewriting.result rubi09_03Rule050FunctionOverTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_03Rule050FunctionOverTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, H1, H2⟩ := hc
  obtain ⟨H3, ⟨H4, H5⟩, H6⟩ := hF
  exact ⟨⟨H3, ⟨H4, H5⟩, H6⟩, rfl⟩

theorem rubi09_03Rule050FunctionOverTrinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule050FunctionOverTrinomialRewriting.heads rubi09_03Rule050FunctionOverTrinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule050FunctionOverTrinomialRewriting.heads], fun E _ => rubi09_03Rule050FunctionOverTrinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi09_03Rule050FunctionOverTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule050FunctionOverTrinomialRewriting.heads rubi09_03Rule050FunctionOverTrinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule050FunctionOverTrinomialRewriting.heads], fun E _ => rubi09_03Rule050FunctionOverTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.conditions rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.body rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.result rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, ⟨H5, H6⟩, H7⟩ := hF
  exact ⟨⟨H3, H4⟩, ⟨H3, H6⟩, H7⟩

theorem rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.heads rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.heads rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
