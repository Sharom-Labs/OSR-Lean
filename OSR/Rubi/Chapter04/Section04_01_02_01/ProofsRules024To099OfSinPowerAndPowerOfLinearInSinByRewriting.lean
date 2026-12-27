module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules024To099
public import OSR.Toolkit.MonomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluated.heads rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluated.heads rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate : CalculusRule := { rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewriting with
  id := rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.var "n")) (.gt (.app2 .mul
      (.var "b") (.var "d")) (.int 0)), .ne (.var "b") (.int 0)] }

noncomputable def rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewriting.heads

theorem rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.conditions rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.body
        rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.result rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate, rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.sin (e + f * x) * h)
  have hn2 : d * b⁻¹ ≠ 0 := by
    rw [show d * b⁻¹ = (d) / (b) by (field_simp <;> ring)]
    exact div_ne_zero (hn1) (H1)
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := d * b⁻¹) (e := (k1 : 𝕜)) (r := d ^ k1 * (b ^ k1)⁻¹) k1 (hn2)
      (by push_cast; ring) (by
      rw [show d * b⁻¹ = d * b ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn3 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hz3 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn3
      (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (d * I.sin (e + f * x)) ^ (-k1) = (d ^ k1)⁻¹ * (I.sin (e + f * x) ^ k1)⁻¹ := by
    rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring, mul_zpow, hz2, hz3]
  have hp2 := L.shift (v := d * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜)) (r := P.pow (d * I.sin
      (e + f * x)) n * ((d ^ k1)⁻¹ * (I.sin (e + f * x) ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn4 : 1 / d ≠ 0 := by
    rw [show 1 / d = (1) / (d) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hn5 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H1) (hn1)
  have hc1 : PowerHasValue P (b / d) (n + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / d) hn4 (by first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hm1 : PowerHasValue P (b * I.sin (e + f * x)) (n + -1 * (k1 : 𝕜)) (P.pow (d * I.sin
      (e + f * x)) n * ((d ^ k1)⁻¹ * (I.sin (e + f * x) ^ k1)⁻¹) * P.pow (b / d) (n + -1 *
      (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : b ≠ 0 := H1; have hz2 : I.sin (e + f * x) ≠ 0 :=
        hn3; first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := b * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜)) (r := P.pow (d * I.sin
      (e + f * x)) n * ((d ^ k1)⁻¹ * (I.sin (e + f * x) ^ k1)⁻¹) * P.pow (b / d) (n + -1 *
      (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz4 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : I.sin (e + f * x) ^ (-k1 - 1) = (I.sin (e + f * x) ^ k1)⁻¹ * (I.sin (e + f * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) hn3 (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (d * I.sin (e + f * x)) ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ * ((I.sin (e + f * x) ^ k1)⁻¹ *
      (I.sin (e + f * x))⁻¹) := by
    rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring, mul_zpow, hz4, hz5]
  have hp4 := L.shift (v := d * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (d * I.sin (e + f * x)) n * ((d ^ k1)⁻¹ * d⁻¹ * ((I.sin (e + f * x) ^ k1)⁻¹ * (I.sin
      (e + f * x))⁻¹))) 1 (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := b * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (d * I.sin (e + f * x)) n * ((d ^ k1)⁻¹ * (I.sin (e + f * x) ^ k1)⁻¹) * P.pow (b / d)
      (n + -1 * (k1 : 𝕜)) * (b * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : (b * I.sin (e + f * x)) ^ k1 = b ^ k1 * I.sin (e + f * x) ^ k1 := by
    rw [show b * I.sin (e + f * x) = b * I.sin (e + f * x) by ring, mul_zpow]
  have hp6 := L.shift (v := b * I.sin (e + f * x)) (e := n) (r := P.pow (d * I.sin (e + f * x)) n *
      ((d ^ k1)⁻¹ * (I.sin (e + f * x) ^ k1)⁻¹) * P.pow (b / d) (n + -1 * (k1 : 𝕜)) *
      (b ^ k1 * I.sin (e + f * x) ^ k1)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H2, hp6.1⟩, ⟨⟨⟨H1, hp1.1⟩, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H3))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1 hn3)))))
      ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (b / d) (n + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / d) hn4 (by first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hm2 : PowerHasValue P (b / d) (n + -1 * (k1 : 𝕜)) (P.pow (b / d) (n + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : d ≠ 0 := hn1; have hz1 : b ≠ 0 := H1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := b / d) (e := n + -1 * (k1 : 𝕜)) (r := P.pow (b / d) (n + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (b / d) (n + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (d * I.sin (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx3 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn3)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize d ^ k1 = X4 at *
  generalize b ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize P.pow (b / d) (n + -1 * (k1 : 𝕜)) = X7 at *
  generalize I.cos (e + f * x) = X8 at *
  field_simp
  ring

theorem rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads
    rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads, rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewriting.heads],
        fun E _ => rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate : CalculusRule := { rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting with
  id := rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting.heads

theorem rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.conditions rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.body
        rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.result rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate, rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := d * I.sin (e + f * x)) (e := p + -1) (r := P.pow (d * I.sin
      (e + f * x)) p * (d * I.sin (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (d * I.sin (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.sin (e + f * x)) p ^ (-k1) = (P.pow (d * I.sin (e + f * x)) p ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.sin (e + f * x)) p) ^ (-k1) = (P.pow (d * I.sin
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.sin (e + f * x)) p = P.pow (d * I.sin (e + f * x)) p * c by
        ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.sin (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.sin (e + f * x)) p) n * ((P.pow (d * I.sin (e + f * x)) p ^ k1)⁻¹ *
      (c ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.sin (e + f * x)) p) n := (show c * P.pow (d * I.sin
      (e + f * x)) p = c * P.pow (d * I.sin (e + f * x)) p by ring) ▸ H3
  have hl1 : P.powDefined (d * I.sin (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) := Mo.powDefined_of_nested_power H2 hd1
      (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
        (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
        ((-k1)) * j + 0, by
        push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
          hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
          by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.sin (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.sin
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.sin (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.sin (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.sin
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.sin (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.sin (e + f * x)) p = P.pow (d * I.sin (e + f * x)) p * c by
        ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.sin (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.sin (e + f * x)) p) n * ((P.pow (d * I.sin
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.sin (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.sin (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r := P.pow
      (d * I.sin (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.sin (e + f * x)) (e := n * p) (r := P.pow (d * I.sin
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.sin (e + f * x)) p ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H1, hp6.1⟩, ⟨⟨hp2.1, H2, hp3.1⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.sin (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.sin (e + f * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (d * I.sin (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination I.sin (e + f * x) * h)
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination d * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.cos (e + f * x) = X8 at *
  field_simp
  ring

theorem rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads
    rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads, rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting.heads],
        fun E _ => rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate : CalculusRule := { rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting with
  id := rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting.heads

theorem rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate.conditions rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate.body
        rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate.result rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate, rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := d * I.cos (e + f * x)) (e := p + -1) (r := P.pow (d * I.cos
      (e + f * x)) p * (d * I.cos (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (d * I.cos (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.cos (e + f * x)) p ^ (-k1) = (P.pow (d * I.cos (e + f * x)) p ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.cos (e + f * x)) p) ^ (-k1) = (P.pow (d * I.cos
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.cos (e + f * x)) p = P.pow (d * I.cos (e + f * x)) p * c by
        ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.cos (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.cos (e + f * x)) p) n * ((P.pow (d * I.cos (e + f * x)) p ^ k1)⁻¹ *
      (c ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.cos (e + f * x)) p) n := (show c * P.pow (d * I.cos
      (e + f * x)) p = c * P.pow (d * I.cos (e + f * x)) p by ring) ▸ H3
  have hl1 : P.powDefined (d * I.cos (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) := Mo.powDefined_of_nested_power H2 hd1
      (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
        (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
        ((-k1)) * j + 0, by
        push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
          hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
          by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.cos (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.cos
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.cos (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.cos (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.cos
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.cos (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.cos (e + f * x)) p = P.pow (d * I.cos (e + f * x)) p * c by
        ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.cos (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.cos (e + f * x)) p) n * ((P.pow (d * I.cos
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.cos (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.cos (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r := P.pow
      (d * I.cos (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.cos (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.cos (e + f * x)) (e := n * p) (r := P.pow (d * I.cos
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.cos (e + f * x)) p ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H1, hp6.1⟩, ⟨⟨hp2.1, H2, hp3.1⟩, hl1, (L.pow_ne hl1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.cos (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.cos (e + f * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (d * I.cos (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination d * h)
  have hn4 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination I.cos (e + f * x) * h)
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.sin (e + f * x) = X8 at *
  field_simp
  ring

theorem rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate.heads
    rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate.heads, rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting.heads],
        fun E _ => rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate : CalculusRule := { rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting with
  id := rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "m")])), .or (.int (.var "m")) (.gt (.var "a")
      (.int 0)), .ne (.var "a") (.int 0)] }

noncomputable def rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting.heads

theorem rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.conditions rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.body
        rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.result rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate, rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ := hz1
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn1 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (H1)
  have hc1 : PowerHasValue P (1 / a) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / a) hn1 (by first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm1 : PowerHasValue P (1 + b * a⁻¹ * I.sin (e + f * x)) (m + -1 * (k1 : 𝕜)) (P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ * P.pow (1 / a) (m + -1 * (k1 : 𝕜))) :=
      (Mo.mul hp2 hc1).congr (by
      have hz0 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : a ≠ 0 :=
        H1; first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := 1 + b * a⁻¹ * I.sin (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ * P.pow (1 / a)
      (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.sin (e + f * x)) ^ (-k1 - 1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ *
      (a + b * I.sin (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (-k1 - 1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ *
      (a + b * I.sin (e + f * x))⁻¹ := hz2
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (((a + b * I.sin (e + f * x)) ^ k1)⁻¹ * (a + b * I.sin
      (e + f * x))⁻¹)) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := 1 + b * a⁻¹ * I.sin (e + f * x)) (e := m + -1 * (k1 : 𝕜) + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ * P.pow (1 / a)
      (m + -1 * (k1 : 𝕜)) * (1 + b * a⁻¹ * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (1 + b * a⁻¹ * I.sin (e + f * x)) ^ k1 = (a + b * I.sin (e + f * x)) ^ k1 *
      (a ^ k1)⁻¹ := by
    rw [show 1 + b * a⁻¹ * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) * a ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul a, show
          (-1 : ℤ) * k1 = -k1 by ring, hz3]
  have hp6 := L.shift (v := 1 + b * a⁻¹ * I.sin (e + f * x)) (e := m) (r := P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ * P.pow (1 / a) (m + -1 * (k1 : 𝕜)) *
      ((a + b * I.sin (e + f * x)) ^ k1 * (a ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H1, hp6.1⟩, H3⟩, ⟨⟨hp1.1, hp2.1⟩, ⟨H1, hp3.1⟩, mul_ne_zero (mul_ne_zero ((L.pow_ne H2))
      (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / a) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / a) hn1 (by first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm2 : PowerHasValue P (1 / a) (m + -1 * (k1 : 𝕜)) (P.pow (1 / a) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : a ≠ 0 := H1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / a) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / a) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / a) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (a + b * I.sin (e + f * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : (a + b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx5 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hn2 : 1 + b * a⁻¹ * I.sin (e + f * x) ≠ 0 := by
    rw [show 1 + b * a⁻¹ * I.sin (e + f * x) = ((a + b * I.sin (e + f * x))) / (a) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.pow.ne_zero _ _ H2)) (H1)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize a ^ k1 = X4 at *
  generalize (a + b * X1) ^ k1 = X5 at *
  generalize P.pow (1 / a) (m + -1 * (k1 : 𝕜)) = X6 at *
  generalize I.cos (e + f * x) = X7 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + b * a⁻¹ * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads
    rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate.heads, rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting.heads],
        fun E _ => rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
