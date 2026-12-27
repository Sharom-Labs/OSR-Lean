module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.QuarterTurn
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-!
# Rubi section 4.1.10: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (Q : AddMulSinEqTwoMulSinSq I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  generalize I.ext.fn "k" [n] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, ⟨i, hi⟩, hc⟩ := hc
  obtain ⟨h0, h1⟩ := hF
  have hb : b ≠ 0 := by grind
  have ha : a ≠ 0 := by grind
  obtain ⟨h3, h3'⟩ := Q a b (e + f * x) (e * 2⁻¹ + a * I.pi * (4 * b)⁻¹ + f * x * 2⁻¹) hb
    (by linear_combination q1) (by field_simp; ring)
  have u0 := L.pow.ne_zero _ _ h1
  generalize e * 2⁻¹ + a * I.pi * (4 * b)⁻¹ + f * x * 2⁻¹ = t at *
  generalize e + f * x = r at *
  have w0 : I.sin t ≠ 0 := by grind
  have hw : 2 * n = ((2 * i - 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hi
  have h2 : P.powDefined (I.sin t) (2 * n) := hw ▸ L.pow.int_defined _ _ w0
  have b0 : 2 * a ≠ 0 := by grind
  have a1 := L.pow.pow_int (2 * a) j
  have a3 := L.pow.int_defined (2 * a) j b0
  rw [← hj] at a1 a3
  subst hj
  have d1 := (L.defined_sub_int j).2 h1
  have d2 := (L.defined_two_sub_int j).2 h2
  have a7 := L.alg.ne_zero _ _ d2
  have h4 : (a + b * I.sin r) ^ j = (2 * a) ^ j * (I.sin t ^ j) ^ 2 := by
    rw [h3, mul_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have s0 := zpow_ne_zero j w0
  have s1 := zpow_ne_zero j b0
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [a1, L.pow_sub_int u0, L.pow_two_sub_int w0, h4]
  have b1 := L.alg.ne_zero _ _ h2
  field_simp

theorem rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting.heads rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting.heads], fun E _ => rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (AddMulSinEqTwoMulSinSq.realWithHeads E)⟩

theorem rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting.heads rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting.heads], fun E _ => rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (AddMulSinEqTwoMulSinSq.complexWithHeads E)⟩

end OSR.Rubi
