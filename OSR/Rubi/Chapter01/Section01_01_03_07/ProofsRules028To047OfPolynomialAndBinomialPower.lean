module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules005To047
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

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.conditions rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.body rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.result rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.integrals rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ⟨(env "v1")⁻¹, env "v1", ?_⟩
  have h1 : env "v1" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.ne (.var "v1") (.int 0)) (by simp [rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution])
  have h2 : ∀ v, env "v1" * v * (env "v1")⁻¹ = v := fun v => by field_simp
  simp [rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "v1") t, by tauto, ?_⟩
  field_simp

theorem rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.heads rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.heads rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_01_03_07Rule047PolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.x rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.conditions rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.body rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.result
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.integrals rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.fn _ (.cons (.variable_of_root_substitution K r) .nil))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule028PolynomialOverBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.conditions rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.body rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.result rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, ⟨-, h3⟩, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  obtain ⟨K, hK, hn'⟩ := L.exists_pos_nat_eq_of_int_pos k hk hk0
  have hn : n = 2 * (K : 𝕜) := by linear_combination 2 * hn'
  have h0 : ∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True) := ⟨-1, rfl, fun _ => trivial⟩
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  rw [and_iff_right (Or.inl h0)]
  have hd := L.lt_natCast _ (2 * K) (by
    rw [← hN, Nat.cast_mul, Nat.cast_ofNat, ← hn]; exact h3)
  refine mul_finiteSum_eq_of_finiteSum_eq (E := I.ext) (Y := I.ext.fn "Pq" [x] * 1) ?_ ?_ ?_
  · exact h4
  · ring
  refine finiteSum_pairs_eq_polynomial_mul hS hf x K hd (1) (fun j => ?_) (by rw [hi, hn]; ring)
  have c1 := coefficient_head_eq_polynomial_coeff hC hf (k := (j : 𝕜)) j rfl
  have c2 := coefficient_head_eq_polynomial_coeff hC hf (k := n * 2⁻¹ + (j : 𝕜)) (K + j) (by rw [hn']; push_cast; rfl)
  have e2 := matched_toInt_pow_eq_pow_nat I x (e := n * 2⁻¹) K hn'
  refine ⟨⟨(matched_toInt_pow_eq_pow_nat I x j rfl).1, ⟨s1, c1.1⟩, ⟨h0, s1, c2.1⟩, h0, e2.1⟩, ?_⟩
  refine Eq.trans ?_ (mul_one _).symm
  exact congrArg₂ (· * ·) (matched_toInt_pow_eq_pow_nat I x j rfl).2
    (congrArg₂ (· + ·) c1.2 (congrArg₂ (· * ·) c2.2 e2.2))

theorem rubi01_01_03_07Rule028PolynomialOverBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads rubi01_01_03_07Rule028PolynomialOverBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_03_07Rule028PolynomialOverBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule028PolynomialOverBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads rubi01_01_03_07Rule028PolynomialOverBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_03_07Rule028PolynomialOverBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_03_07Rule028PolynomialOverBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.conditions rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.body rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.result rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h2, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  obtain ⟨K, hK, hn'⟩ := L.exists_pos_nat_eq_of_int_pos k hk hk0
  have hn : n = 2 * (K : 𝕜) := by linear_combination 2 * hn'
  have h0 : ∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True) := ⟨-1, rfl, fun _ => trivial⟩
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  rw [and_iff_right (Or.inl h0)]
  have hK0 : (K : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hK1 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hn0 : n ≠ 0 := by rw [hn]; exact mul_ne_zero two_ne_zero hK0
  generalize hd : (Heads.polynomialOfFunction fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  refine mul_finiteSum_eq_of_finiteSum_eq (E := I.ext) (Y := I.ext.fn "Pq" [x]) ?_ ?_ ?_
  · exact ⟨h2, h4⟩
  · ring
  refine finiteSum_residue_classes_eq_polynomial hS hf x K hK (fun j => coeffSumHalf I _ x (fun v => (j : 𝕜) + v * n
      * 2⁻¹) (fun v => v * n * 2⁻¹))
    (fun j => 2 * (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * (j : 𝕜))
        * n⁻¹ + 1)
    (fun j => ((N : ℚ) - j) * (K : ℚ)⁻¹ + 1)
    (fun j => by rw [hN, hn]; push_cast; field_simp; ring)
    (fun j => by rw [hd]; field_simp; linarith)
    (fun j k => by
      have h := coefficient_mul_power_term hC hf x (i := (j : 𝕜) + k * n * 2⁻¹) (e := k * n * 2⁻¹) (j + k * K) (k
          * K)
        (by rw [hn]; push_cast; ring) (by rw [hn]; push_cast; ring)
      exact ⟨⟨⟨h0, h.1.1⟩, h0, h.1.2⟩, h.2⟩)
    (fun j r => ?_)
    (by rw [hi, hn]; ring)
  exact ⟨⟨(matched_toInt_pow_eq_pow_nat I x j rfl).1, ⟨hE, ⟨-1, rfl, fun _ => hn0⟩⟩, r⟩,
      congrArg₂ (· * ·) ((matched_toInt_pow_eq_pow_nat I x j rfl).2) rfl⟩

theorem rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_03_07Rule038PolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
