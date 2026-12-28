module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Shifting the quadratic order using conjugate affine factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The scale and the balance suffice for the integer shift of the quadratic order. -/
def rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales : CalculusRule := { rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:28"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales.conditions rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales.body rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales.result rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales, rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hbal, ⟨j, rfl⟩, hd⟩ := hc
  obtain ⟨hU, hQ⟩ := hF
  let U := d + e * x
  let V := d + -1 * e * x
  let Q := a + c * x ^ 2
  have h : d ^ 2 * Q = a * (U * V) := by
    dsimp [U, V, Q]
    linear_combination x ^ 2 * hbal
  have hu := L.pow.ne_zero _ _ hU
  have hq := L.pow.ne_zero _ _ hQ
  have ha : a ≠ 0 := by
    intro hA
    exact mul_ne_zero (pow_ne_zero 2 hd) hq (by rw [h, hA, zero_mul])
  have hv : V ≠ 0 := by
    intro hV
    exact mul_ne_zero (pow_ne_zero 2 hd) hq (by simpa [hV] using h)
  have hd2 : P.powDefined d (2 * (j : 𝕜)) := by
    rw [show 2 * (j : 𝕜) = ((2 * j : ℤ) : 𝕜) by push_cast; ring]
    exact L.pow.int_defined d _ hd
  have hqj : P.powDefined Q ((j : 𝕜) + p) := by
    rw [add_comm]; exact L.pow.defined_add_int j hQ
  have hvj := L.pow.int_defined V j hv
  have haj := L.pow.int_defined a j ha
  refine ⟨⟨hqj, hvj, L.alg.ne_zero V j hvj⟩, ⟨hd2, haj, L.alg.ne_zero a j haj⟩, ?_⟩
  change P.pow d _ * (P.pow a _)⁻¹ * (P.pow Q _ * (P.pow V _)⁻¹) = P.pow U _ * P.pow Q p
  have H := congrArg (fun y : 𝕜 => y ^ j) h
  simp only [mul_zpow] at H
  rw [show 2 * (j : 𝕜) = ((2 * j : ℤ) : 𝕜) by push_cast; ring, add_comm (j : 𝕜) p,
    L.pow.pow_add_int Q p j hq, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int]
  rw [show d ^ (2 * j) = (d ^ 2) ^ j by rw [← zpow_natCast d 2, ← zpow_mul]; rfl]
  have haJ := zpow_ne_zero j ha
  have hvJ := zpow_ne_zero j hv
  field_simp
  linear_combination P.pow Q p * H


theorem rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales_holds_real : rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales_holds_complex : rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule028LinearPowerTimesQuadraticBinomialPowerRewritingAtWrittenScales_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
