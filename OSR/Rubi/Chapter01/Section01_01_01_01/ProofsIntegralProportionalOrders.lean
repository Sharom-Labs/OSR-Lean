module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralRescaledBaseInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral orders of affine and polynomial bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The integral order of the rescaled base removes its branch-cut restriction. -/
def rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting with
    id := "integration.rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder"
    conditions := .int (.app2 .mul (.var "i") (.var "p")) :: rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.heads

theorem rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder.conditions rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder.body rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder.result rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "i" = i, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨horder, q1, q4, q2, q3⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hm : P.powDefined (a * x) m := by grind
  have hi : P.powDefined x i := by grind
  have hb : P.powDefined (b * P.pow x i) p := by grind
  have ax0 := L.pow.ne_zero _ _ hm
  have hz : P.powDefined (a * x) (i * p) := by
    obtain ⟨k, hk⟩ := horder
    rw [hk]
    exact L.pow.int_defined _ _ ax0
  have x0 := right_ne_zero_of_mul ax0
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hb hb (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.mul_int x i j hi
  obtain ⟨l, hl⟩ := q4
  subst hl
  have ei : (l : 𝕜) * (j : 𝕜) = ((l * j : ℤ) : 𝕜) := by push_cast; rfl
  have m3 := L.pow.int_defined a (l * j) q2
  obtain ⟨m4, g4⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-(l * j)) (l * (p + -1 * j)) hz hz (by push_cast; ring)
  obtain ⟨m5, g5⟩ := L.alg.add _ _ _ hm hz
  have m6 := L.pow.int_defined b j q3
  refine ⟨by grind, by grind, by ring, ?_⟩
  have n1 := L.pow_ne hz
  have n2 := zpow_ne_zero j q3
  have n3 := zpow_ne_zero (l * j) q2
  have n4 := zpow_ne_zero (l * j) x0
  rw [g1, g4, g5, ei, L.pow.pow_int, L.pow.pow_int]
  simp only [L.pow.pow_int, zpow_neg, zpow_zero, zpow_one, mul_one, mul_zpow, ← zpow_mul]
  generalize P.pow (a * x) (l * p) = y1 at *
  generalize a ^ (l * j) = y2 at *
  generalize x ^ (l * j) = y3 at *
  generalize b ^ j = y4 at *
  field_simp

theorem rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder.heads rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder.heads, rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.heads], fun E _ => ?_⟩
  exact rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)

theorem rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder_instance : IntegralRescaledBaseInstance rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting ["a"] := by
  refine ⟨?_, ?_, ?_⟩
  · integral_rescaled_base_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder, rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting]
  · filter_upwards [isOpen_ne.mem_nhds (show (2 : ℂ) ≠ 0 by norm_num)] with t ht
    integral_rescaled_base_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder, rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting]
    have hone : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    grind
  · integral_rescaled_base_values [rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewritingIntegralAffineOrder, rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting]

end OSR.Rubi
