module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules061To072OfXPowerTimesQuarticPowerOverQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RadicandsFromConditions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 1.2.2.4 #64, with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "a", "c", "p", "d", "e"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202472
  description := "Rubi 4.17.3.0 1.2.2.4 #64"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#64"

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, Hg2, H1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = 2 * (k2 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz2
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hz3 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H7 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -1 * d * e⁻¹) (e := 2 * (k2 : 𝕜) * 2⁻¹) (r := (-1 : 𝕜) ^ k2
      * d ^ k2 * (e ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (inv_ne_zero (H7)))
      (by ring) (by
      rw [show -1 * d * e⁻¹ = (-1 : 𝕜) * d * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H8)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz4)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨⟨⟨hp5.1, hp1.1⟩, hp6.1⟩,
      ⟨H7, hp3.1⟩, hp4.1⟩, H11⟩, ⟨⟨⟨⟨H7, hp3.1⟩, hp4.1⟩, hp5.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1 H7))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx2 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H7)
  have hx3 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hx4 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize e ^ k2 = X6 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X7 at *
  generalize e ^ k1 = X8 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule064XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * m * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

theorem rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion .complex := by
  refine holdsForAllExponentsWithHeads_of_turned_of_radicands [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]
    (by decide) rfl rfl rfl rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_off_all_cuts.1 ?_ fun E _ δ h0 h1 =>
      rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)
        (root_defined_of_pow_defined_of_not_int_turned E δ)
  intro E _ env hc v hv e he
  simp only [List.mem_singleton] at he
  subst e
  have hp := hc (.nint (.var "p")) (by exact List.mem_cons_self) |>.2
  change ¬ (∃ k : ℤ, intValue? (env "p") = some k) at hp
  have hn : ¬ ∃ k : ℤ, env "p" = k := fun ⟨k, h⟩ => hp ⟨k, (intValue?_eq_some_iff _ _).2 h⟩
  change HasValueOffCuts _ _ .complex _ _ (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) ∧ _
  simp only [HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, rubi01_02_02_04Rule065XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.any_cons, List.any_nil,
    List.contains_cons, List.contains_nil, String.reduceEq, beq_self_eq_true, Bool.or_true, Bool.false_or, Bool.true_or, true_and, and_true,
    Function.update_self, Function.update_of_ne (by decide : "p" ≠ "x")] at hv ⊢
  have hpow := hv.1.2.2
  rcases hpow with ⟨hf, _⟩ | hpow
  · cases hf
  change _ ∈ Complex.slitPlane ∨ _ at hpow
  exact ⟨⟨hv.1.2.1.1, hv.1.2.1.2⟩, hpow.resolve_right (fun h => hn h.2)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (-1 * d * e⁻¹) (m * 2⁻¹) := by tauto
  have hp1 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp2 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  have hz2 := L.alg.ne_zero _ _ hp2
  have hx : P.powDefined x m := by tauto
  have hxz := L.alg.ne_zero _ _ hx
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * m * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hx (e := -1 * m) (by ring)
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz2 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hT2]
  clear hc hv hF
  generalize P.pow (-1 * d * e⁻¹) (m * 2⁻¹) = y0 at *
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y1 at *
  generalize P.pow (e) (2 * p) = y2 at *
  generalize P.pow x m = X at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

theorem rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion .complex := by
  refine holdsForAllExponentsWithHeads_of_turned_of_radicands [(.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]
    (by decide) rfl rfl rfl rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_off_all_cuts.1 ?_ fun E _ δ h0 h1 =>
      rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)
        (root_defined_of_pow_defined_of_not_int_turned E δ)
  intro E _ env hc v hv e he
  simp only [List.mem_singleton] at he
  subst e
  have hp := hc (.nint (.var "p")) (by exact List.mem_cons_self) |>.2
  change ¬ (∃ k : ℤ, intValue? (env "p") = some k) at hp
  have hn : ¬ ∃ k : ℤ, env "p" = k := fun ⟨k, h⟩ => hp ⟨k, (intValue?_eq_some_iff _ _).2 h⟩
  change HasValueOffCuts _ _ .complex _ _ (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) ∧ _
  simp only [HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.any_cons, List.any_nil,
    List.contains_cons, List.contains_nil, String.reduceEq, beq_self_eq_true, Bool.or_true, Bool.false_or, Bool.true_or, true_and, and_true,
    Function.update_self, Function.update_of_ne (by decide : "p" ≠ "x")] at hv ⊢
  have hpow := hv.1.2.2
  rcases hpow with ⟨hf, _⟩ | hpow
  · cases hf
  change _ ∈ Complex.slitPlane ∨ _ at hpow
  exact ⟨hv.1.2.1, hpow.resolve_right (fun h => hn h.2)⟩

end

end OSR.Rubi
