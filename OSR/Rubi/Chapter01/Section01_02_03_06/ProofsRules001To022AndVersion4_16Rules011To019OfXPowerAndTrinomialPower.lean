module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules001To022AndUnreleasedRule022AndVersion4_16Rules011To019
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.mul_of_left_is_factor (fun _ => evalWithPowers_pow_eq_pow_sub_one (hc _
    (List.mem_of_getElem? (i := 1) rfl))) (.fn _ (.cons .pow_eq_var_of_power_substitution .nil))) (.pow (.app2 _ (.app2 _
    (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.app2 _ (.var rfl) (.pow_eq_sq_of_power_substitution K A hv (hc _
    (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_02_03_06Rule001XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 7) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    2) rfl)) hn) (.fn _ (.cons .pow_eq_var_of_power_substitution .nil))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _
    (.var rfl) .pow_eq_var_of_power_substitution)) (.app2 _ (.var rfl) (.pow_eq_sq_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i
    := 0) rfl))))) (.var rfl) (by decide))

theorem rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.fn _ (.cons
    (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl)
    .nil))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial rfl))) (.app2 _ (.var rfl)
    (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_eq_two_mul (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial, trivial⟩ (K.evalWithPowers_two_mul_parameter (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.x rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.conditions rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.body rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.result
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.integrals rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.fn _ (.cons (.variable_of_root_substitution K r)
    .nil))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.app2 _ (.var
    rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by
    decide))

theorem rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩, rfl⟩

theorem rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_06Version4_16Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting.conditions rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting.body rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting.result rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨⟨H7, H8, H9⟩, ⟨H8, H11⟩, H12⟩, rfl⟩

theorem rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting.heads rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting.heads rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_03_06Version4_16Rule011XPowerTimesPolynomialInXPowerOverTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨s1, h1⟩, -, ⟨k, hk⟩, hk0, hc0, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨hm, -⟩, h2, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  obtain ⟨K, hK, hn⟩ := L.exists_pos_nat_eq_of_int_pos k hk hk0
  have hK0 : (K : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hK1 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hn0 : n ≠ 0 := by rw [hn]; exact hK0
  generalize hd : (Heads.polynomialOfFunction fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  refine mul_finiteSum_eq_of_finiteSum_eq (E := I.ext) (Y := I.ext.fn "Pq" [x]) ?_ ?_ ?_
  · exact ⟨hm, h2, h4⟩
  · ring
  refine finiteSum_residue_classes_eq_polynomial hS hf x K hK (fun j => coeffSum I _ x (fun v => (j : 𝕜) + v * n) (fun v => v
      * n))
    (fun j => (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * (j : 𝕜))
        * n⁻¹ + 1)
    (fun j => ((N : ℚ) - j) * (K : ℚ)⁻¹ + 1)
    (fun j => by rw [hN, hn]; push_cast; field_simp; ring)
    (fun j => by rw [hd]; field_simp; linarith)
    (fun j k => coefficient_mul_power_term hC hf x (j + k * K) (k * K)
      (by rw [hn]; push_cast; rfl) (by rw [hn]; push_cast; rfl))
    (fun j r => ?_)
    (by rw [hn]; ring)
  exact ⟨⟨⟨⟨(matched_toInt_pow_eq_pow_nat I d j rfl).1, ⟨-1, rfl,
      fun _ h => pow_ne_zero j hc0 ((matched_toInt_pow_eq_pow_nat I d j rfl).2.symm.trans h)⟩⟩,
      (matched_toInt_pow_eq_pow_nat I (d * x) j rfl).1⟩, ⟨hE, ⟨-1, rfl, fun _ => hn0⟩⟩, r⟩,
      congrArg₂ (· * ·) ((congrArg₂ (fun a b => a⁻¹ * b) (matched_toInt_pow_eq_pow_nat I d j rfl).2
      (matched_toInt_pow_eq_pow_nat I (d * x) j rfl).2).trans (by rw [mul_pow,
          inv_mul_cancel_left₀ (pow_ne_zero j hc0)])) rfl⟩

theorem rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_03_06Rule013XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
