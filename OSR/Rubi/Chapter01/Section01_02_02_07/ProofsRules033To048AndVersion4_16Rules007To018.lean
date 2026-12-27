module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules001To048AndUnreleasedRules025To040AndVersion4_16Rules007To018
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.conditions rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.body rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.result rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, ⟨k2, rfl⟩, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k1 H12 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H12
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H12))⟩, ⟨H10, hp1.1⟩, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H12))
  have hx2 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hs1 := L.root_sq _ hr1
  generalize (d + e * x ^ 2) ^ k2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize I.ext.fn "Px" [x ^ 2] = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.heads rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.heads rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, hi1⟩, ⟨k2, rfl⟩, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨H8, hp1.1⟩, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hx2 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize (d + e * x ^ 2) ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize I.ext.fn "Px" [x ^ 2] = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.conditions rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.body rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.result rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hd, -, -, -, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨⟨-, hm⟩, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pr" [v], fun v => I.ext.fnDefined "Pr" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pr" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pr" [v]] []
        * P.pow 2 (-1) + 1) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pr" [v]] [] + 1) * P.pow 2 (-1))
    (N * 2⁻¹ + 1) ((N + 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, hm⟩, h3⟩, h4⟩, ⟨⟨⟨⟨hE, h2⟩, r1⟩, p1.1⟩, h3⟩, h4⟩, hd, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (f * x) m * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c
      * x ^ 4) p +
      1 * f⁻¹ * (T * P.pow (f * x) (m + 1) * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c
          * x ^ 4) p) =
      Y * P.pow (f * x) m * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    generalize P.pow (f * x) m = X
    field_simp
  exact key _ _ _ r2

theorem rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_07Rule033PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.conditions rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.body rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.result rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hd, -, -, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨⟨-, hm⟩, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pr" [v], fun v => I.ext.fnDefined "Pr" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pr" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pr" [v]] []
        * P.pow 2 (-1) + 1) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pr" [v]] [] + 1) * P.pow 2 (-1))
    (N * 2⁻¹ + 1) ((N + 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, hm⟩, h3⟩, h4⟩, ⟨⟨⟨⟨hE, h2⟩, r1⟩, p1.1⟩, h3⟩, h4⟩, hd, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (f * x) m * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p +
      1 * f⁻¹ * (T * P.pow (f * x) (m + 1) * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p) =
      Y * P.pow (f * x) m * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    generalize P.pow (f * x) m = X
    field_simp
  exact key _ _ _ r2

theorem rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_07Rule034PolynomialTimesXPowerTimesTwoPolynomialPowersExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.conditions rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.body rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.result rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pr" [v], fun v => I.ext.fnDefined "Pr" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pr" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pr" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pr" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h3⟩, h4⟩, ⟨⟨⟨hE, h2⟩, r1⟩, h3⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p + x * T
      * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p = Y * P.pow (d + e
      * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_07Rule047PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.conditions rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.body rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.result rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pr" [v], fun v => I.ext.fnDefined "Pr" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pr" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pr" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pr" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h3⟩, h4⟩, ⟨⟨⟨hE, h2⟩, r1⟩, h3⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p + x * T
      * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p = Y * P.pow (d + e * x ^ 2) q
      * P.pow (a + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_07Rule048PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerExpansion.heads]) _ rfl)⟩

end

end OSR.Rubi
