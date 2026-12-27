module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The denominator condition shared by the strengthened and derived rules. -/
def rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator : Condition :=
  .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e"))
    (.app2 .add (.var "m") (.int 1))) (.int 0)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The denominator condition shared by the RUBI variant and its order-free generalization. -/
def rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator : Condition :=
  .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a")
    (.pow (.var "b") (.int 2))) (.var "e")) (.var "n"))
    (.app2 .add (.var "p") (.int 1))) (.int 0)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The polynomial identity underlying RUBI 1.1.3.4 #27. -/
theorem rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReduction_coefficient_identity {K : Type} [CommRing K]
    (a b c d m n p x : K) :
    c ^ 2 * ((m + 1) * (a + b * x) + b * n * (p + 1) * x) -
      x * (b * c ^ 2 * n * (p + 1) + c * (b * c - 2 * a * d) * (m + 1) -
        a * (m + 1) * d ^ 2 * x) = a * (m + 1) * (c + d * x) ^ 2 := by
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The residual polynomial and the differentiated boundary term recombine. -/
theorem rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReduction_coefficient_identity {K : Type} [CommRing K]
    (a b c d m n p x : K) :
    (a + b * x) * ((b * c - a * d) ^ 2 * (m + 1) +
      b ^ 2 * c ^ 2 * n * (p + 1) + a * b * d ^ 2 * n * (p + 1) * x) -
      (b * c - a * d) ^ 2 * ((m + 1) * (a + b * x) + b * n * (p + 1) * x) =
      a * b ^ 2 * n * (p + 1) * (c + d * x) ^ 2 := by
  ring

end

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.conditions rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.body rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.result rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hz1 : e ^ (k1 + 1) = e ^ k1
      * e := zpow_eq_of_exponent_shift (n := k1) H3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hb1 : (e * x) ^ (k1 + 1) = e ^ k1 * e * (x ^ k1 * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + 1) (r := P.pow (e * x) m * (e ^ k1 * e
      * (x ^ k1 * x))) 1 (k1 + 1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + 1) (r := e ^ k1 * e) (k1 + 1) (H3)
      (by push_cast; ring) (hz1)
  have hb2 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp4 := L.shift (v := e * x) (e := m + (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m * (e ^ k1
      * x ^ k1)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  refine ⟨⟨⟨H10, hp1.1, H12⟩, hp1.1⟩, ⟨⟨⟨hp2.1, hp1.1, hp6.1⟩, hp3.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H3)) (H3))) (H2)⟩,
      mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + (k1 : 𝕜) * (p + 2) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_real : rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .real := rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_complex : rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_04Rule024XPowerTimesBinomialPowerTimesBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
