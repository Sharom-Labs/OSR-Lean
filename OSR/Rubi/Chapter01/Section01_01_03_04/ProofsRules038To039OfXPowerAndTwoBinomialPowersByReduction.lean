module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction with
  id := rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.heads

theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.conditions rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.body
        rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.result rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz1 : e ^ (2 * k1 - 1) = (e ^ k1) ^ 2
      * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (e ^ k1) ^ 2 * e⁻¹) (2
      * k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (1 - 2 * k1) = ((e ^ k1) ^ 2)⁻¹
      * e := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) (-2) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (e * x) ^ (1 - 2 * k1) = ((e ^ k1) ^ 2)⁻¹ * e * (((x ^ k1) ^ 2)⁻¹ * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * e * (((x ^ k1) ^ 2)⁻¹ * x))) 1 (1 - 2 * k1) H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz6 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb2 : (e * x) ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz5, hz6]
  have hp5 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H11 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz7)
  have hp7 := L.shift (v := e * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (e * x) m
      * (((e ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H11 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H13 H15 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + 1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.shift (v := c + d * x ^ k1) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ k1) q) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : b * d * (m + (k1 : 𝕜) * (p + q) + 1) ≠ 0 := by
    rw [show b * d * (m + (k1 : 𝕜) * (p + q) + 1) = b * d * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H8)) (hn1)
  refine ⟨⟨⟨⟨hp7.1, hp1.1, H13⟩, hp1.1, H15⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, hp1.1,
      hp9.1⟩, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : m + (k1 : 𝕜) * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : m + (k1 : 𝕜) * (p + q) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.heads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.heads, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.heads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate.heads, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction with
  id := rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.heads

theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.conditions rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.body
        rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.result rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Hg2, Hg3, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hz1 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (1 - k1) = (e ^ k1)⁻¹
      * e := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (e * x) ^ (1 - k1) = (e ^ k1)⁻¹ * e * ((x ^ k1)⁻¹ * x) := by
    rw [show e * x = e * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (e * x) m
      * ((e ^ k1)⁻¹ * e * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (e * x) m
      * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H12 H14 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : b * (m + (k1 : 𝕜) * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + (k1 : 𝕜) * (p + q) + 1) = b * (m + p * (k1 : 𝕜) + q * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, hp1.1, H12⟩, hp1.1, hp11.1⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, hp1.1,
      H14⟩, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn3 : m + (k1 : 𝕜) * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.heads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.heads, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.heads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate.heads, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
