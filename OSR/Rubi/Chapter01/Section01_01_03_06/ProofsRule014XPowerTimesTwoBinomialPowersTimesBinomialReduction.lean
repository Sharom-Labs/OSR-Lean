module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = 1/x`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.body rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.result rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H1)
      (by ring) (rfl)
  have hp4 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hb1 : (g * x) ^ k1 = g ^ k1 * x ^ k1 := by
    rw [show g * x = g * x by ring, mul_zpow]
  have hp6 := L.shift (v := g * x) (e := m + (k1 : 𝕜)) (r := P.pow (g * x) m * (g ^ k1
      * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H11 H13 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * g * (m + 1) ≠ 0 := by
    rw [show a * g * (m + 1) = a * g * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * g ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * g ^ k1 * (m + 1) = g ^ k1 * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H1)) (H2)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, hp1.1, H11⟩, hp1.1, hp10.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hp1.1, H13⟩,
      hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize g ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
