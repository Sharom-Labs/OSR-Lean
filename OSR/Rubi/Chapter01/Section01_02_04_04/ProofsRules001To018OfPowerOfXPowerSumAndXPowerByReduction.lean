module

public import OSR.Rubi.Chapter01.Section01_02_04_04.StatedRules001To018
public import OSR.Toolkit.ReductionFormula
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

/-! # Rubi section 1.2.4.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.conditions rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.body rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.result
      rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.integrals rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 3) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow .of_linear_substitution (.var rfl) (by decide)) (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl))
    (by decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x = "x" from rfl])) (by
    decide))))) (.pow (.app2 _ (.app2 _ (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by
    decide))) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))) (.app2 _ (.var rfl)
    (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 1) rfl)) (by decide) rfl (by simp
    [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.var rfl) (by
    decide))

theorem rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution .real :=
  rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution .complex :=
  rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11, H12⟩ := hc
  obtain ⟨⟨H13, H14⟩, ⟨⟨H15, H16⟩, H17⟩, H18⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H15 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H15 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz2
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H13))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := x) (e := (k1 : 𝕜) + m) (r := P.pow x m * x ^ k1) 1 k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H18 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩, hp3.1⟩, hp12.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩,
      hp3.1⟩, H18⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H18)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * q + 1 = D2 at *
  generalize eD3 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule002XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, -, Hg1, rfl, ⟨k1, hi1⟩, Hg2, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz1
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + m) (r := P.pow x m * x ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H15 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1 * 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, H15⟩,
      mul_ne_zero (H1) (H2)⟩, mul_ne_zero (H1) (H2)⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H12)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H15)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : a * (X2⁻¹ * X3) + c * (X2 * X3) = D1 at *
  generalize eD2 : m + p * (-r + (k1 : 𝕜)) + 1 = D2 at *
  generalize eD3 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule003XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Ho2, -, -, Ho3, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb3 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz2
  have hp4 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H11 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (-k1) = (x ^ k1)⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hz4 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb5 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz4
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb5]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb6 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb6]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H16 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp11.2, hp12.2]
  have hn1 : q - (k1 : 𝕜) ≠ 0 := fun h => H5 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (q - (k1 : 𝕜)) * (4 * a
        * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (hn3)
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H13, hp2.1⟩, hp3.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H13, hp2.1⟩,
      hp3.1⟩, hp11.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H13)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule004XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, Ho2, rfl, ⟨k1, hi1⟩, Hg1, Ho3, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1) (r := P.pow x m
      * ((x ^ k1)⁻¹ * x)) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp5 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r)) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * c * (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (p + 1) = 2 * a * c * r
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)) (H4)) (hn1)
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩,
      hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H10)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : -r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜)) ≠ 0 := fun h => H4 (by linear_combination h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : -r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜)) = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule005XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11, H12⟩ := hc
  obtain ⟨⟨H13, H14⟩, ⟨⟨H15, H16⟩, H17⟩, H18⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H15 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H15 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz2
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H13))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H15 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + q) (r := P.pow x m * P.pow x q) 1 1 0 H13 H15
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H18 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩, hp3.1⟩, hp12.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H15, hp2.1⟩,
      hp3.1⟩, H18⟩, mul_ne_zero (mul_ne_zero (H11) (H2)) (H3)⟩,
      mul_ne_zero (mul_ne_zero (H11) (H2)) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H18)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * (2 * (k1 : 𝕜) + -1 * q) + 1 = D2 at *
  generalize eD3 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule006XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, Hg1, rfl, ⟨k1, hi1⟩, Hg2, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10,
      H11⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz1
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (-r + (k1 : 𝕜))) (r := P.pow x m * (P.pow x r)⁻¹
      * x ^ k1) 1 (-1) k1 H12 H13
      rfl (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H16 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1 * 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  have hn1 : m + p * r + p * (k1 : 𝕜) + r + 1 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : m + p * r + p * (k1 : 𝕜) + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn3 : (m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1) * (m + p
      * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2 * p + 1) + 1) ≠ 0 := by
    rw [show (m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1) * (m + p
        * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
        * p + 1) + 1) = (m + p * r + p * (k1 : 𝕜) + r + 1) * (m + p * r + p * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, H16⟩, hn3⟩,
      hn3⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H13)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H16)
  have hn4 : m + p * (2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : a * (X2⁻¹ * X3) + c * (X2 * X3) = D1 at *
  generalize eD2 : m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1 = D2 at *
  generalize eD3 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Ho2, -, -, Ho3, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q + 1) (r := P.pow x m * (P.pow x q)⁻¹
      * x) 1 (-1) 1 H11 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q + 1 + -1) (r := P.pow x m
      * (P.pow x q)⁻¹) 1 (-1) 0 H11 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz2
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q) (r := P.pow x m * (P.pow x q)⁻¹) 1 (-1) 0 H11 H13
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H16 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp11.2, hp12.2]
  have hn1 : q - (k1 : 𝕜) ≠ 0 := fun h => H5 (by linear_combination -1 * h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : a * ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (q - (k1 : 𝕜)) * (4
        * a * c - b ^ 2) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H6)) (hn3)
  refine ⟨⟨⟨hp10.1, hp1.1⟩, ⟨⟨H13, hp2.1⟩, hp3.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp4.1, hp1.1⟩, ⟨⟨H13, hp2.1⟩,
      hp3.1⟩, hp11.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H13)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule008XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, Ho2, rfl, ⟨k1, hi1⟩, Hg1, Ho3, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜)) + 1) (r := P.pow x m * P.pow x r
      * ((x ^ k1)⁻¹ * x)) 1 1 (1 - k1) H9 H10
      rfl (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜)) + 1 + -1) (r := P.pow x m
      * P.pow x r * (x ^ k1)⁻¹) 1 1 (-k1) H9 H10
      rfl (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜))) (r := P.pow x m * P.pow x r
      * (x ^ k1)⁻¹) 1 1 (-k1) H9 H10
      rfl (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * c * (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (p + 1) = 2 * a * c * r
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)) (H4)) (hn1)
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩,
      hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H10)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : -r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜)) ≠ 0 := fun h => H4 (by linear_combination h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : -r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜)) = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule009XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, Ho2, Ho3, -, -, Ho4, H2, H3, H4, H5, H6, H7, H8, H9,
      H10, H11⟩ := hc
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H14 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H14 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb3 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz2
  have hp4 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H12 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (-k1) = (x ^ k1)⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H12 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp8 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H14 rfl
      (by push_cast; ring) (by rw [hb5]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * (k1 : 𝕜) + q) (r := P.pow x m * P.pow x q
      * (x ^ k1)⁻¹) 1 1 (-k1) H12 H14
      rfl (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H17 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨⟨H14, hp2.1⟩, hp3.1⟩, H17⟩, ⟨⟨⟨hp4.1, ⟨⟨H14, hp2.1⟩, hp3.1⟩, hp10.1⟩,
      mul_ne_zero (H10) (H2)⟩, mul_ne_zero (H10) (H2)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, -, Ho2, Ho3, rfl, ⟨k1, hi1⟩, Hg1, Ho4, H1, H2, H3, H4, H5, H6, H7, H8,
      H9⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1) (r := P.pow x m
      * ((x ^ k1)⁻¹ * x)) 1 (1 - k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp4 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1
      * (-r + (k1 : 𝕜) + r) + (-r + (k1 : 𝕜))) (r := P.pow x m * (P.pow x r)⁻¹) 1 (-1) 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H14 ⊢
  have hp9 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  refine ⟨⟨⟨hp7.1, hp8.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp9.1⟩,
      mul_ne_zero (H8) (H1)⟩, mul_ne_zero (H8) (H1)⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H11)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, Ho1, H1, ⟨k1, rfl⟩, Hg1, -, -, -, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8, H9,
      H10, H11⟩ := hc
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H14 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H14 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q + 1) (r := P.pow x m * (P.pow x q)⁻¹
      * x) 1 (-1) 1 H12 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * q + 1 + -1) (r := P.pow x m
      * (P.pow x q)⁻¹) 1 (-1) 0 H12 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp8 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H14 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (k1 : 𝕜) + -1 * q) (r := P.pow x m * (P.pow x q)⁻¹
      * x ^ k1) 1 (-1) k1 H12 H14
      rfl (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H17 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨⟨H14, hp2.1⟩, hp3.1⟩, H17⟩, ⟨⟨⟨hp4.1, ⟨⟨H14, hp2.1⟩, hp3.1⟩, hp10.1⟩,
      mul_ne_zero (H7) (H2)⟩, mul_ne_zero (H7) (H2)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule012XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction.body rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction.result rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨Ho1, -, -, -, rfl, ⟨k1, hi1⟩, Hg1, -, -, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜)) + 1) (r := P.pow x m * P.pow x r
      * ((x ^ k1)⁻¹ * x)) 1 1 (1 - k1) H10 H11
      rfl (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜)) + 1 + -1) (r := P.pow x m
      * P.pow x r * (x ^ k1)⁻¹) 1 1 (-k1) H10 H11
      rfl (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x m * P.pow x r) 1 1 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H14 ⊢
  have hp9 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  refine ⟨⟨⟨hp7.1, hp8.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp9.1⟩,
      mul_ne_zero (H6) (H1)⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H11)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : m + p * (-r + (k1 : 𝕜)) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_04_04Rule013XPowerTimesBinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.conditions rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.body rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.result rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * n + -1 * q) (r := (P.pow x q)⁻¹
      * P.pow x n ^ 2) (-1) 2 0 H14 H15
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹) 2 (-2) 0 H15 H14
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (k1 : 𝕜) * q) (r := P.pow x m
      * P.pow x q ^ k1) 1 k1 0 H12 H14
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H17 ⊢
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H17) (by
    rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹ * P.pow x n ^ 2) = (P.pow x n ^ 2
        * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
        * (1 / P.pow x q) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), h, zero_mul])
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H14) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
      * P.pow x n ^ 2)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * ((P.pow x q)⁻¹
          * P.pow x n ^ 2) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2 * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2 * (P.pow x q ^ 2)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
        * (P.pow x q ^ 2)⁻¹) = ((P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
        * a)) / (P.pow x q ^ 2) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H14))
  have hz2 : P.pow x q ^ (-(2
      * k1)) = ((P.pow x q ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H14) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
      * (P.pow x q ^ 2)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * P.pow x q
      * b + P.pow x q ^ 2 * a) ^ k1 * ((P.pow x q ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x n ^ 2
          * (P.pow x q ^ 2)⁻¹) = (P.pow x n ^ 2 * c + P.pow x n * P.pow x q * b + P.pow x q ^ 2
          * a) * P.pow x q ^ (-2 : ℤ) by (generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨hp4.1, hp2.1⟩, ⟨hp2.1, hp3.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx3 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H14))
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow x (n + -1 * q) = X4 at *
  generalize P.pow x (2 * n + -1 * q) = X5 at *
  generalize X2 ^ k1 = X6 at *
  generalize (X3 ^ 2 * c + X3 * X2 * b + X2 ^ 2 * a) ^ k1 = X7 at *
  field_simp

theorem rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := rubi01_02_04_04Rule001XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the monomial factor outside the root wherever the remaining radicand is off its cut. -/
def rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewriting with
  id := "integration.rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))]
  description := "Square-root monomial extraction away from the cut of the new radicand" }

def rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `n = 3`, `q = 1`, `r = 5`, `j = 2`, `m = 1/2`, all coefficients `1`, at `x = 1`. -/
theorem rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts.heads rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts, rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "j" = j, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at hc hF ⊢
  casesm* _ ∧ _
  have hj : j = n + -1 * q := by assumption
  have hr : r = 2 * n + -1 * q := by assumption
  have hq : q = 1 := by assumption
  have hn : n = 3 := by assumption
  subst j r n q
  norm_num at hF ⊢
  have p1 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 1 = x := L.pow.pow_one x
  have p2 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 2 = x ^ 2 := by simpa using L.pow.pow_int x 2
  have p3 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 3 = x ^ 3 := by simpa using L.pow.pow_int x 3
  have p4 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 4 = x ^ 4 := by simpa using L.pow.pow_int x 4
  have p5 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 5 = x ^ 5 := by simpa using L.pow.pow_int x 5
  simp only [p1, p2, p3, p4, p5] at hF ⊢
  casesm* _ ∧ _
  let W : ℂ → ℂ := fun x => a * x + b * x ^ 3 + c * x ^ 5
  let U : ℂ → ℂ := fun x => a + b * x ^ 2 + c * x ^ 4
  let V : ℂ → ℂ := fun x => P.pow x (2 : ℂ)⁻¹
  have b0 : b ≠ 0 := by assumption
  have hvar : HasNonzeroDerivativeNear t U := by
    refine ((hasNonzeroDerivativeNear_quadratic (b := b) (c := c) (HasNonzeroDerivativeNear.sq t)
      (.of_forall fun x => ((hasDerivAt_id' x).fun_pow 2).differentiableAt) (.inl b0)).const_add a).congr ?_
    intro x
    dsimp [U]
    ring
  have hnear : ∀ᶠ x in 𝓝 t, P.powDefined x 3 := by assumption
  have hnz := hnear.mono fun x h => L.pow.ne_zero x 3 h
  have pD (k : ℤ) : ∀ᶠ x in 𝓝 t, P.powDefined x k := hnz.mono fun x h => L.pow.int_defined x k h
  refine ⟨⟨?_, hvar⟩, fun cut => ?_⟩
  · exact ⟨by simpa using pD 2, by simpa using pD 4⟩
  have hm : m = 1 * (2 : ℂ)⁻¹ ∨ m = -1 * (2 : ℂ)⁻¹ := by assumption
  have hmNear : ∀ᶠ x in 𝓝 t, P.powDefined x m := by assumption
  have hhalf : ∀ᶠ x in 𝓝 t, P.powDefined x (2 : ℂ)⁻¹ := hmNear.mono fun x hd => by
    rcases hm with hm | hm
    · simpa only [hm, one_mul] using hd
    · have ht := L.pow.shift_defined x m 1 hd
      have he : m + ((1 : ℤ) : ℂ) = (2 : ℂ)⁻¹ := by rw [hm]; norm_num
      rwa [he] at ht
  have hV : ContinuousAt V t := (L.pow.deriv _ _ hhalf.self_of_nhds).continuousAt.comp continuousAt_id
  have hVsq : ∀ᶠ x in 𝓝 t, V x ^ 2 = x := hhalf.mono fun x hx => by
    have he := (L.alg.add x (2⁻¹) (2⁻¹) hx hx).2
    rw [show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, L.pow.pow_one, ← pow_two] at he
    exact he.symm
  have eWV : ∀ᶠ x in 𝓝 t, W x = V x ^ 2 * U x := hVsq.mono fun x hx => by rw [hx]; dsimp [W, U]; ring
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
  have d5 : P.powDefined t 5 := by simpa using L.pow.int_defined t 5 nt
  have dV : P.powDefined t (1 / 2) := by simpa only [one_div] using hhalf.self_of_nhds
  have hM : P.powDefined t (m + -(1 / 2)) := by
    rcases hm with hm | hm
    · rw [hm]; norm_num
      simpa using L.pow.int_defined t 0 nt
    · rw [hm]; norm_num
      simpa using L.pow.int_defined t (-1) nt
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
  rw [show (2 * m + -1) / 2 = m + -(1 / 2) by ring, ← (L.alg.add t _ _ dV hM).2,
    show (1 : ℂ) / 2 + (m + -(1 / 2)) = m by ring]
  ring

end

end OSR.Rubi
