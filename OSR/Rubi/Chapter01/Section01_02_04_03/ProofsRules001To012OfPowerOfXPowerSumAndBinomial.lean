module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_03.StatedRules001To012
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.VariesQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.conditions rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.body rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.result
      rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.integrals rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 3) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var_of_eq
    (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedWithPowers]) (by simp
    [evalWithPowers, show rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.pow (.app2 _ (.app2 _ (.app2 _ (.var
    rfl) (.pow .of_linear_substitution (.var rfl) (by decide))) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var
    rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem?
    (i := 1) rfl)) (by decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x = "x" from
    rfl])) (by decide)))) (.var rfl) (by decide))

theorem rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution .real :=
  rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_04_03Rule012BinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting.conditions rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting.body rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting.result rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "j" = j, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩ := hF
  exact ⟨⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩, rfl⟩

theorem rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule011BinomialTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting.conditions rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting.body rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting.result rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H12 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹) 2 (-2) 0 H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) * q) (r := P.pow x q ^ k1) k1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H15 ⊢
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H12)
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by
    rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2) = (P.pow x n ^ 2
        * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
        * (1 / P.pow x q) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), h, zero_mul])
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
          * P.pow x n ^ 2) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2 * (P.pow x q ^ 2)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
        * (P.pow x q ^ 2)⁻¹) = ((P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
        * a)) / (P.pow x q ^ 2) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H12))
  have hz2 : P.pow x q ^ (-(2
      * k1)) = ((P.pow x q ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H12) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * ((P.pow x q ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
          * (P.pow x q ^ 2)⁻¹) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
          * a) * P.pow x q ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨hp4.1, hp2.1⟩, ⟨hp2.1, hp3.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H13)
  have hx3 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H12))
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (n + -1 * q) = X3 at *
  generalize P.pow x (2 * n + -1 * q) = X4 at *
  generalize X1 ^ k1 = X5 at *
  generalize (X2 ^ 2 * c + X2 * X1 * b + X1 ^ 2 * a) ^ k1 = X6 at *
  field_simp

theorem rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule001BinomialTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "c" = c,
      env "j" = j, env "p" = p at *
  obtain ⟨Ho1, Hg1, rfl, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := q + r + -1 * q) (r := P.pow x r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := q + r + -1 * q + -1) (r := P.pow x r * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := 2 * (q + r) + -1 * q + -1) (r := P.pow x (2 * (q + r) + -1
      * q) * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + -1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) (e := p + -1
      * 1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨H11, hp1.1⟩, ⟨H11, H12⟩, hp6.1⟩, ⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, mul_ne_zero (H1) (H2)⟩,
      mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x r = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x (2 * (q + r) + -1 * q) = X3 at *
  generalize P.pow (a * X2 + c * X3) p = X4 at *
  generalize eD1 : a * X2 + c * X3 = D1 at *
  generalize eD2 : p * (2 * (q + r) + -1 * q) + 1 = D2 at *
  generalize eD3 : p * q + (q + r + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "c" = c,
      env "j" = j, env "p" = p at *
  obtain ⟨Ho1, Ho2, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * q + 1) (r := (P.pow x q)⁻¹ * x) (-1) 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := q + r + -1 * q) (r := P.pow x r) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * q + 1 + -1) (r := (P.pow x q)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := q + r + -1 * q + -1) (r := P.pow x r * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := 2 * (q + r) + -1 * q + -1) (r := P.pow x (2 * (q + r) + -1
      * q) * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := -1 * q) (r := (P.pow x q)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hp8 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + 1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q)) p * (a
      * P.pow x q + c * P.pow x (2 * (q + r) + -1 * q))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + c * P.pow x (2 * (q + r) + -1
      * q)) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * (q + r + -1 * q) * (p + 1) * 2 * a * c ≠ 0 := by
    rw [show a * (q + r + -1 * q) * (p + 1) * 2 * a * c = 2 * c * r * (p + 1) * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H3)) (hn1))
        (pow_ne_zero _ H4)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, ⟨H9, H10⟩, hp8.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H9, H10⟩, hp8.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : q + r + -1 * q ≠ 0 := fun h => H3 (by linear_combination h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x (2 * (q + r) + -1 * q) = X3 at *
  generalize P.pow (a * X2 + c * X3) p = X4 at *
  generalize eD1 : q + r + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, Hg1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12⟩ := hc
  obtain ⟨H13, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H14 H15
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q + -1) (r := P.pow x n * (P.pow x q)⁻¹
      * x⁻¹) 1 (-1) (-1) H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2
      * x⁻¹) (-1) 2 (-1) H14 H15
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H17 ⊢
  have hp7 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2))⁻¹) 1 (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2))⁻¹) 1 (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2]
  refine ⟨⟨⟨H14, hp1.1⟩, ⟨⟨H14, H15⟩, hp2.1⟩, hp8.1⟩, ⟨⟨⟨hp1.1, ⟨⟨H14, H15⟩, hp2.1⟩, H17⟩,
      mul_ne_zero (mul_ne_zero (H11) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (H11) (H2)) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx3 : a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H17)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2)) p = X3 at *
  generalize eD1 : a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2) = D1 at *
  generalize eD2 : p * (2 * n + -1 * q) + 1 = D2 at *
  generalize eD3 : p * q + (n + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule006BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q, env "b" = b,
      env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, Ho2, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, ⟨⟨H12, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H12 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * q + 1) (r := (P.pow x q)⁻¹ * x) (-1) 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -1 * q + 1 + -1) (r := (P.pow x q)⁻¹) (-1) 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q + -1) (r := P.pow x n * (P.pow x q)⁻¹
      * x⁻¹) 1 (-1) (-1) H13 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q + -1) (r := (P.pow x q)⁻¹ * P.pow x n ^ 2
      * x⁻¹) (-1) 2 (-1) H12 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := -1 * q) (r := (P.pow x q)⁻¹) (-1) 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H15 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p * (a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c
      * ((P.pow x q)⁻¹ * P.pow x n ^ 2)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn1 : -n + q ≠ 0 := fun h => H4 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : a * (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * (n + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-n + q) * (4 * a
        * c - b ^ 2) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H5)) (hn3)
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨⟨H12, H13⟩, hp2.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp3.1, hp1.1⟩, ⟨⟨H12, H13⟩, hp2.1⟩,
      hp10.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H12)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2 + c * (X1⁻¹ * X2 ^ 2)) p = X3 at *
  generalize eD1 : n + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_03Rule008BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the monomial factor outside the root wherever the remaining radicand is off its cut. -/
def rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_04_03Rule005LinearOverSqrtQuarticRewriting with
  id := "integration.rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))]
  description := "Square-root monomial extraction away from the cut of the new radicand" }

def rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `n = 3`, `q = 2`, `r = 4`, `j = 1`, all coefficients `1`, at `x = 1`. -/
theorem rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts.heads rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_04_03Rule005LinearOverSqrtQuarticRewritingAwayFromBranchCuts, rubi01_02_04_03Rule005LinearOverSqrtQuarticRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "j" = j, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at hc hF ⊢
  casesm* _ ∧ _
  have hj : j = n + -1 * q := by assumption
  have hr : r = 2 * n + -1 * q := by assumption
  have hq : q = 2 := by assumption
  have hn : n = 3 := by assumption
  subst j r n q
  norm_num at hF ⊢
  have p1 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 1 = x := L.pow.pow_one x
  have p2 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 2 = x ^ 2 := by simpa using L.pow.pow_int x 2
  have p3 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 3 = x ^ 3 := by simpa using L.pow.pow_int x 3
  have p4 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 4 = x ^ 4 := by simpa using L.pow.pow_int x 4
  simp only [p1, p2, p3, p4] at hF ⊢
  casesm* _ ∧ _
  let W : ℂ → ℂ := fun x => a * x ^ 2 + b * x ^ 3 + c * x ^ 4
  let U : ℂ → ℂ := fun x => a + b * x + c * x ^ 2
  let V : ℂ → ℂ := fun x => x
  have b0 : b ≠ 0 := by assumption
  have hvar : HasNonzeroDerivativeNear t U := by
    refine ((hasNonzeroDerivativeNear_quadratic (b := b) (c := c) (HasNonzeroDerivativeNear.var t)
      (.of_forall fun x => differentiableAt_id) (.inl b0)).const_add a).congr ?_
    intro x
    dsimp [U]
    ring
  have hnear : ∀ᶠ x in 𝓝 t, P.powDefined x 3 := by assumption
  have hnz := hnear.mono fun x h => L.pow.ne_zero x 3 h
  have pD (k : ℤ) : ∀ᶠ x in 𝓝 t, P.powDefined x k := hnz.mono fun x h => L.pow.int_defined x k h
  refine ⟨⟨?_, hvar⟩, fun cut => ?_⟩
  · exact ⟨by simpa using pD 1, by simpa using pD 2⟩
  have hV : ContinuousAt V t := continuousAt_id
  have eWV : ∀ᶠ x in 𝓝 t, W x = V x ^ 2 * U x := .of_forall fun x => by dsimp [W, U, V]; ring
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have ed : ∀ᶠ x in 𝓝 t, I.rootDefined (W x) 2 := by assumption
  have er : ∀ᶠ x in 𝓝 t, I.root (W x) 2 ≠ 0 := by assumption
  have hW := ed.self_of_nhds
  have wR := er.self_of_nhds
  have w0 := (L.radicand_ne_zero_of_root_ne_zero ⟨hW, wR⟩).2
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, Complex.slitPlane_ne_zero cut⟩).2.2.2
  have v0 : V t ≠ 0 := fun h => w0 (by rw [eWV.self_of_nhds, h, zero_pow two_ne_zero, zero_mul])
  have hu : DifferentiableAt ℂ U t := by dsimp [U]; fun_prop
  have hw : DifferentiableAt ℂ W t := by dsimp [W]; fun_prop
  have hd := L.hasDerivAt_mul_root_div_root_of_eventually_sq_mul hu.hasDerivAt hw.hasDerivAt hV hU hW w0 eWV
  have nt := hnz.self_of_nhds
  have d1 : P.powDefined t 1 := by simpa using L.pow.int_defined t 1 nt
  have d2 : P.powDefined t 2 := by simpa using L.pow.int_defined t 2 nt
  have d3 : P.powDefined t 3 := hnear.self_of_nhds
  have d4 : P.powDefined t 4 := by simpa using L.pow.int_defined t 4 nt
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 2
  · simpa only [W, U, V, P, pow_one, one_div] using hd
  rotate_right 1
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' first | assumption | trivial | apply And.intro)
  generalize I.root (U t) 2 = S at uR ⊢
  generalize I.root (W t) 2 = T at wR ⊢
  generalize V t = X at v0 ⊢
  field_simp

end

end OSR.Rubi
