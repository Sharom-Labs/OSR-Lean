module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules009To024AndVersion4_16Rule010
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.conditions rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.body rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.result rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.integrals rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ⟨(env "v1")⁻¹, env "v1", ?_⟩
  have h1 : env "v1" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.ne (.var "v1") (.int 0)) (by simp [rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution])
  have h3 : env "n2" = 2 * env "n" := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
      hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution])
  have h2 : ∀ v, env "v1" * v * (env "v1")⁻¹ = v := fun v => by field_simp
  simp [rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, h1, h2, h3]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "v1") t, by tauto, ?_⟩
  field_simp

theorem rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.heads rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.heads rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_02_03_05Rule024PolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.x rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.conditions rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.body rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.result
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.integrals rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.fn _ (.cons (.variable_of_root_substitution K r) .nil))) (.pow
    (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.app2 _ (.var rfl)
    (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by
    decide))

theorem rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  exact ⟨⟨H6, ⟨H7, H8⟩, H9⟩, rfl⟩

theorem rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_05Rule023PolynomialTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.conditions rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.body rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.result rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  exact ⟨⟨⟨H5, H6⟩, ⟨H5, H8⟩, H9⟩, rfl⟩

theorem rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.heads rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.heads rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_03_05Version4_16Rule010PolynomialInXPowerOverTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.body rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.result rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨s1, h1⟩, -, ⟨k, hk⟩, hk0, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h2, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  obtain ⟨K, hK, hn⟩ := L.exists_pos_nat_eq_of_int_pos k hk hk0
  have hK0 : (K : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hK1 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hn0 : n ≠ 0 := by rw [hn]; exact hK0
  generalize hd : (Heads.polynomialOfFunction fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  refine mul_finiteSum_eq_of_finiteSum_eq (E := I.ext) (Y := I.ext.fn "Pq" [x]) ?_ ?_ ?_
  · exact ⟨h2, h4⟩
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
  exact ⟨⟨(matched_toInt_pow_eq_pow_nat I x j rfl).1, ⟨hE, ⟨-1, rfl, fun _ => hn0⟩⟩, r⟩,
      congrArg₂ (· * ·) ((matched_toInt_pow_eq_pow_nat I x j rfl).2) rfl⟩

theorem rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_03_05Rule016PolynomialTimesTrinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
