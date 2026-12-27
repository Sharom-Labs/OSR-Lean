module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules014To022
public import OSR.Toolkit.MonomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated.heads rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated.heads rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate : CalculusRule := { rubi04_01_01_01Rule022PowerOfLinearInSinRewriting with
  id := rubi04_01_01_01Rule022PowerOfLinearInSinRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.var "n")) (.gt (.var "a")
      (.int 0)), .ne (.var "a") (.int 0)] }

noncomputable def rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate.heads : List HeadSemantics := rubi04_01_01_01Rule022PowerOfLinearInSinRewriting.heads

theorem rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate.conditions rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate.body
        rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate.result rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate, rubi04_01_01_01Rule022PowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  have hp1 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : (a + b * I.sin (c + d * x)) ^ (-k1) = ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (a + b * I.sin (c + d * x)) ^ (-k1) = ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ := hz1
  have hp2 := L.shift (v := a + b * I.sin (c + d * x)) (e := n + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹) 1 (-k1) hF rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn1 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (H1)
  have hc1 : PowerHasValue P (1 / a) (n + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / a) hn1 (by first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm1 : PowerHasValue P (1 + b * a⁻¹ * I.sin (c + d * x)) (n + -1 * (k1 : 𝕜)) (P.pow (a + b * I.sin
      (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * P.pow (1 / a) (n + -1 * (k1 : 𝕜))) :=
      (Mo.mul hp2 hc1).congr (by
      have hz0 : a ≠ 0 := H1; have hz1 : a + b * I.sin (c + d * x) ≠ 0 :=
        (L.pow.ne_zero _ _ hF); first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := 1 + b * a⁻¹ * I.sin (c + d * x)) (e := n + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * P.pow (1 / a)
      (n + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.sin (c + d * x)) ^ (-k1 - 1) = ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ *
      (a + b * I.sin (c + d * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) (-1) (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (c + d * x)) ^ (-k1 - 1) = ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ *
      (a + b * I.sin (c + d * x))⁻¹ := hz2
  have hp4 := L.shift (v := a + b * I.sin (c + d * x)) (e := n + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (a + b * I.sin (c + d * x)) n * (((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * (a + b * I.sin
      (c + d * x))⁻¹)) 1 (-k1 - 1) hF rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := 1 + b * a⁻¹ * I.sin (c + d * x)) (e := n + -1 * (k1 : 𝕜) + -1) (r :=
      P.pow (a + b * I.sin (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * P.pow (1 / a)
      (n + -1 * (k1 : 𝕜)) * (1 + b * a⁻¹ * I.sin (c + d * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : a ^ (-k1) = (a ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (1 + b * a⁻¹ * I.sin (c + d * x)) ^ k1 = (a + b * I.sin (c + d * x)) ^ k1 *
      (a ^ k1)⁻¹ := by
    rw [show 1 + b * a⁻¹ * I.sin (c + d * x) = (a + b * I.sin (c + d * x)) * a ^ (-1 : ℤ) by
        (generalize I.sin (c + d * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul a, show
          (-1 : ℤ) * k1 = -k1 by ring, hz3]
  have hp6 := L.shift (v := 1 + b * a⁻¹ * I.sin (c + d * x)) (e := n) (r := P.pow (a + b * I.sin
      (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ k1)⁻¹ * P.pow (1 / a) (n + -1 * (k1 : 𝕜)) *
      ((a + b * I.sin (c + d * x)) ^ k1 * (a ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H1, hp6.1⟩, ⟨⟨hp1.1, hp2.1⟩, ⟨H1, hp3.1⟩, mul_ne_zero (mul_ne_zero ((L.pow_ne hF))
      (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ hF))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / a) (n + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / a) hn1 (by first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm2 : PowerHasValue P (1 / a) (n + -1 * (k1 : 𝕜)) (P.pow (1 / a) (n + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : a ≠ 0 := H1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / a) (e := n + -1 * (k1 : 𝕜)) (r := P.pow (1 / a) (n + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / a) (n + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (a + b * I.sin (c + d * x)) n ≠ 0 := (L.pow_ne hF)
  have hx3 : (a + b * I.sin (c + d * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ hF))
  have hx4 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx5 : a + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn2 : 1 + b * a⁻¹ * I.sin (c + d * x) ≠ 0 := by
    rw [show 1 + b * a⁻¹ * I.sin (c + d * x) = ((a + b * I.sin (c + d * x))) / (a) by
        (generalize I.sin (c + d * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.pow.ne_zero _ _ hF)) (H1)
  generalize I.sin (c + d * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize a ^ k1 = X3 at *
  generalize (a + b * X1) ^ k1 = X4 at *
  generalize P.pow (1 / a) (n + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.cos (c + d * x) = X6 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + b * a⁻¹ * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate.heads
    rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate.heads, rubi04_01_01_01Rule022PowerOfLinearInSinRewriting.heads],
        fun E _ => rubi04_01_01_01Rule022PowerOfLinearInSinRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
