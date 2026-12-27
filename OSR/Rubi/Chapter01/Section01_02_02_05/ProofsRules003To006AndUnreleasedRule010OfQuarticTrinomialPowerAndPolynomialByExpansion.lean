module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRules003To008AndUnreleasedRules008To010
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EvenPolynomialPrimitives
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated.heads rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated.heads rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.conditions rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.body rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.result rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pn" [v], fun v => I.ext.fnDefined "Pn" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pn" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pn" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pn" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h4⟩, ⟨⟨hE, h2⟩, r1⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (a + b * x ^ 2 + c * x ^ 4) p + x * T * P.pow (a + b * x ^ 2 + c
      * x ^ 4) p = Y * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.conditions rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.body rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.result rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h4⟩, ⟨⟨hE, h2⟩, r1⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (a + b * x ^ 2 + c * x ^ 4) p + x * T * P.pow (a + b * x ^ 2 + c
      * x ^ 4) p = Y * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

open OSR.Toolkit in
private theorem antiderivative_of_even_quartic_coefficients {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.conditions rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.body rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.result := by
  intro env hc t hF
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  have pow_four (v : 𝕜) : P.pow v 4 = v ^ 4 := by simpa using L.pow_int (u := v) 4
  have toInt_neg_one : I.toInt? (-1 : 𝕜) = some (-1) := by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_ofNat, exists_eq_left', Option.some.injEq, exists_const,
    L.pow.pow_neg_one, L.pow.pow_two, pow_four, toInt_neg_one, Int.reduceNeg, Int.reduceLT, true_implies] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨_, hdegree⟩, ⟨_, h2⟩, ⟨_, h4⟩, ⟨_, hpoly⟩, ha, _, _, _⟩ := hc
  let q : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  have hf : Heads.IsPolynomialFunction q := (hP _ _).1 hpoly
  let g : PartialFunction 𝕜 := ⟨fun v => q.val (v ^ 2), fun v => q.dom (v ^ 2)⟩
  have hg : ∀ v, g.dom v ∧ g.val v = q.val (v ^ 2) := fun v => ⟨(hf.choose_spec (v ^ 2)).1, rfl⟩
  obtain ⟨k0, k2, k4, hk0, hk2, hk4, hv⟩ := coefficients_even LP hC hX hf hg (Or.inr hdegree.symm)
  dsimp only [Heads.polynomialCoefficient, g, q] at hk0 hk2 hk4 hv
  simp only [hk0.2, hk2.2, hk4.2] at h2 h4 ⊢
  let u := fun v : 𝕜 => a + b * v ^ 2 + c * v ^ 4
  have du : HasDerivAt u (2 * b * t + 4 * c * t ^ 3) t := by
    unfold u
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).fun_add
      (((hasDerivAt_id' t).fun_pow 4).const_mul c) using 1
    ring
  have hs : ∃ v, g.dom v := ⟨t, (hg t).1⟩
  refine ⟨hF.mono fun v hv' => ⟨⟨⟨hs, hk0.1⟩, L.pow.defined_add_one hv'.2⟩, Or.inl ha⟩, ?_⟩
  have dF := OSR.Toolkit.PowerDerivativeLaws.hasDerivAt_mul_shifted_power L.pow ((hasDerivAt_id' t).const_mul k0) du hF.self_of_nhds.2
  refine (dF.mul_const a⁻¹).congr_deriv ?_
  rw [hv t]
  have he : k0 * 1 * u t + k0 * t * (p + 1) * (2 * b * t + 4 * c * t ^ 3) = (k0 + k2 * t ^ 2 + k4 * t ^ 4) * a := by
    dsimp only [u]
    linear_combination -t ^ 2 * h2 - t ^ 4 * h4
  rw [he]
  generalize P.pow (u t) p = U
  field_simp

theorem rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm .real :=
  ⟨by simp [rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_even_quartic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)⟩

theorem rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_even_quartic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)⟩

open OSR.Toolkit in
private theorem antiderivative_of_even_sextic_coefficients {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.conditions rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.body rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.result := by
  intro env hc t hF
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  have pow_four (v : 𝕜) : P.pow v 4 = v ^ 4 := by simpa using L.pow_int (u := v) 4
  have toInt_neg_one : I.toInt? (-1 : 𝕜) = some (-1) := by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_ofNat, exists_eq_left', Option.some.injEq, exists_const,
    L.pow.pow_neg_one, L.pow.pow_two, pow_four, toInt_neg_one, Int.reduceNeg, Int.reduceLT, true_implies] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨_, hdegree⟩, ⟨_, h6⟩, ⟨_, h4⟩, ⟨_, hpoly⟩, ha, _, _, _⟩ := hc
  let q : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  have hf : Heads.IsPolynomialFunction q := (hP _ _).1 hpoly
  let g : PartialFunction 𝕜 := ⟨fun v => q.val (v ^ 2), fun v => q.dom (v ^ 2)⟩
  have hg : ∀ v, g.dom v ∧ g.val v = q.val (v ^ 2) := fun v => ⟨(hf.choose_spec (v ^ 2)).1, rfl⟩
  obtain ⟨k0, k2, k4, k6, hk0, hk2, hk4, hk6, hv⟩ := coefficients_even_degree_le_six hC hX hf hg hdegree
  dsimp only [Heads.polynomialCoefficient, g, q] at hk0 hk2 hk4 hk6 hv
  simp only [hk0.2, hk2.2, hk4.2, hk6.2] at h6 h4 ⊢
  let u := fun v : 𝕜 => a + b * v ^ 2 + c * v ^ 4
  have du : HasDerivAt u (2 * b * t + 4 * c * t ^ 3) t := by
    unfold u
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).fun_add
      (((hasDerivAt_id' t).fun_pow 4).const_mul c) using 1
    ring
  have hDen : (3 * a ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
  have hs : ∃ v, g.dom v := ⟨t, (hg t).1⟩
  refine ⟨hF.mono fun v hv' => ⟨⟨⟨⟨hs, hk0.1⟩, ⟨hs, hk2.1⟩, hs, hk0.1⟩, L.pow.defined_add_one hv'.2⟩, Or.inl hDen⟩, ?_⟩
  let e := a * k2 + -1 * b * k0 * (2 * p + 3)
  let f := fun v : 𝕜 => v * (3 * a * k0 + e * v ^ 2)
  have df : HasDerivAt f (3 * a * k0 + 3 * e * t ^ 2) t := by
    unfold f
    convert (hasDerivAt_id' t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul e).const_add (3 * a * k0)) using 1
    ring
  have dF := OSR.Toolkit.PowerDerivativeLaws.hasDerivAt_mul_shifted_power L.pow df du hF.self_of_nhds.2
  refine (dF.mul_const (3 * a ^ 2)⁻¹).congr_deriv ?_
  rw [hv t]
  have he : (3 * a * k0 + 3 * e * t ^ 2) * u t + f t * (p + 1) * (2 * b * t + 4 * c * t ^ 3) =
      (k0 + k2 * t ^ 2 + k4 * t ^ 4 + k6 * t ^ 6) * (3 * a ^ 2) := by
    dsimp only [u, f, e]
    linear_combination -t ^ 4 * h4 - t ^ 6 * h6
  rw [he]
  generalize P.pow (u t) p = U
  field_simp

theorem rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm .real :=
  ⟨by simp [rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_even_sextic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)⟩

theorem rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_even_sextic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)⟩

end

end OSR.Rubi
