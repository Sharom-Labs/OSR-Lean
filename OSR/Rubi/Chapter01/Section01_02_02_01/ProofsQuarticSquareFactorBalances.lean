module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRule007
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # Rewriting perfect-square quartic factors at their written powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A perfect square with the written powers defined on the source domain. -/
def rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain : CalculusRule := { rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:4"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain.conditions rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain.body rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain.result rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain, rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, hq2, ⟨k, hk⟩, he, hc0⟩ := hc
  obtain ⟨⟨h1, h2⟩, ⟨-, h3⟩, h4⟩ := hF
  have hx := L.pow.ne_zero _ _ h2
  have p0 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 h1 rfl (by push_cast; ring)
    (by simp)
  rw [p0.2] at h4 ⊢
  have h5 := L.pow.ne_zero _ _ h4
  generalize P.pow x n = X at *
  have hq3 : c * d ^ 2 = a
      * e ^ 2 := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) hc0) (by
    linear_combination (2 * c * d + b * e) * hq2 + e ^ 2 * hq1)
  have e1 : (a + b * X + c * X ^ 2) * e ^ 2 = c * (d + e * X) ^ 2 := by
    linear_combination -hq3 - e * X * hq2
  obtain rfl : q = 2 * (k : 𝕜) := by linear_combination 2 * hk
  have p1 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (r := (e ^ (2 : ℕ)) ^ k) (2
      * k) he (by push_cast; ring) (by exact_mod_cast zpow_mul e 2 k)
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (r := ((d + e * X) ^ (2 : ℕ)) ^ k) (2
      * k) hx (by push_cast; ring) (by exact_mod_cast zpow_mul (d + e * X) 2 k)
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p4 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h4 rfl (by push_cast; ring) rfl
  have h6 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, zpow_one]
  refine ⟨⟨⟨h1, p0.1⟩, p4.1⟩, ⟨p1.1, p3.1, h6⟩, ?_⟩
  have e2 : (e ^ 2) ^ k * (a + b * X + c * X ^ 2) ^ k = c ^ k * ((d + e * X) ^ 2) ^ k := by
    rw [← mul_zpow, ← mul_zpow, ← e1, mul_comm]
  generalize ((d + e * X) ^ 2) ^ k = s at *
  generalize (a + b * X + c * X ^ 2) ^ k = t at *
  generalize c ^ k = r at *
  generalize P.pow (a + b * X + c * X ^ 2) p = w at *
  field_simp
  linear_combination u * w * e2

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_real : rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain.HoldsForAllExponents .real := rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_off_all_cuts : rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain.HoldsOffAllCuts .complex := rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_complex : rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_off_all_cuts

end

/-- A perfect square with the written powers defined on the source domain. -/
def rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain : CalculusRule := { rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:7"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "c") (.int 0) ] }

def rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.conditions rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.body rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.result rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  dsimp only [rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain, rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting] at hc hF ⊢
  slope_values [rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨hK, rfl, hc⟩ := hc
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have hx0 := L.pow.ne_zero _ _ hx
  have hx4 := L.pow_sub_one (p := n) hx0
  have hx5 := L.pow_sub_one (p := 2 * n) hx0
  have e : c * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      (((b * (2)⁻¹) + (c * P.pow (x) (n)))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) hc.2.1 (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.heads rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.heads, rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.heads rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain.heads, rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_01Rule007FunctionTimesTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- A perfect square with the written powers defined on the source domain. -/
def rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain : CalculusRule := { rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:1"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain.conditions rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain.body rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain.result
      rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  dsimp only [rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain, rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting] at hc hF ⊢
  slope_values [rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨n, h⟩ := hc.2.1
  have e : 4 * c * (a + b * x ^ 2 + c * x ^ 4) = (b + 2 * c * x ^ 2) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ hF
  have w0 : b + 2 * c * x ^ 2 ≠ 0 := by grind
  have d : P.powDefined (b + 2 * c * x ^ 2) (2 * p) := by
    rw [show 2 * p = (n : 𝕜) from h]
    exact L.pow.int_defined _ _ w0
  have h1 := L.alg.ne_zero _ _ d
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain_holds_real : rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain.HoldsForAllExponents .real :=
  rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws (InterpretationLaws.real)

theorem rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain_holds_complex : rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Version4_16Rule001QuarticTrinomialPowerRewritingOnSquareFactorDomain_holds_of_laws (InterpretationLaws.complex)

end OSR.Rubi
