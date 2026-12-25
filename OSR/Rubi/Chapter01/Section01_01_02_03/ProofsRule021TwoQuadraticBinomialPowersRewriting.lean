module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRule021
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.body rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.result rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x ^ 2) (e := (k2 : 𝕜)) (r := (c + d
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : (c + d * x ^ 2) ^ (-k2) = ((c + d
      * x ^ 2) ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x ^ 2) (e := -1 * (k2 : 𝕜)) (r := ((c + d
      * x ^ 2) ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, hp3.1, inv_ne_zero ((zpow_ne_zero k2 (L.pow.ne_zero _ _ H7)))⟩, ?_⟩
  have hx1 : (c + d * x ^ 2) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  generalize (a + b * x ^ 2) ^ k1 = X1 at *
  generalize (c + d * x ^ 2) ^ k2 = X2 at *
  field_simp

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
