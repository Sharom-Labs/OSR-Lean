module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = 1/x`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule := {rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction with
  id := rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.app2 .add
      (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q")))
      (.var "n")) (.int 1)) (.int 0)]}

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.body
        rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Hg2, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H13 H15 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : m + p * (k1 : 𝕜) + q
      * (k1 : 𝕜) + (k1 : 𝕜) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : b * g * (m + (k1 : 𝕜) * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * g * (m + (k1 : 𝕜) * (p + q + 1) + 1) = b * g * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H1)) (hn1)
  have hn3 : b * (m + (k1 : 𝕜) * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * (m + (k1 : 𝕜) * (p + q + 1) + 1) = b * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨⟨⟨H11, hp1.1, H13⟩, hp1.1, hp8.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H15⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hn4 : m + (k1 : 𝕜) * (p + q + 1) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
