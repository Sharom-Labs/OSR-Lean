module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 4.7.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  have s := L.fn.sq (e + f * x)
  obtain ⟨⟨_, j, hj⟩, q1, q2, _, ⟨n1, hn⟩, ⟨n2, hn2⟩, hc⟩ := hc
  obtain ⟨⟨hp, h1⟩, h2'⟩ := hF
  have h2 : P.powDefined (c + d * I.sin (e + f * x)) m := by
    have := L.pow.shift_defined _ _ (-n2) h2'
    rwa [show n + ((-n2 : ℤ) : 𝕜) = m by push_cast; grind] at this
  have v0' := L.pow.ne_zero _ _ h2
  have h5 := L.pow.pow_add_int (c + d * I.sin (e + f * x)) m n2 v0'
  rw [show m + (n2 : 𝕜) = n by grind] at h5
  have h6 := L.pow.pow_int (c + d * I.sin (e + f * x)) n2
  have h7 := L.pow.int_defined (c + d * I.sin (e + f * x)) n2 v0'
  rw [← hn2] at h6 h7
  have h3 : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, h4⟩ := L.conjugate_pow_mul_eq_of_product_eq_square (K := K) hj h1 h2
    (fun h => hn ▸ L.pow.int_defined _ _ h) (by grind) h3
  rw [mul_zpow] at h4
  have a1 := L.pow.pow_int a j
  have a2 := L.pow.pow_int c j
  have a3 := L.pow.int_defined a j (by grind)
  have a4 := L.pow.int_defined c j (by grind)
  rw [← hj] at a1 a2 a3 a4
  have a5 := L.alg.ne_zero _ _ d4
  have l := logDeriv_eq_half_sum_of_conjugate_product (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 v0 w0 h3 (by grind)
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.heads rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.heads], fun E _ => rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.heads rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting.heads], fun E _ => rubi04_07_09Rule090LinearPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.conditions rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.body rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.result rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  have s := L.fn.sq (e + f * x)
  obtain ⟨⟨_, j, hj⟩, q1, q2, _, ⟨n1, hn⟩, ⟨n2, hn2⟩, hc⟩ := hc
  obtain ⟨⟨hp, h1⟩, h2'⟩ := hF
  have h2 : P.powDefined (c + d * I.cos (e + f * x)) m := by
    have := L.pow.shift_defined _ _ (-n2) h2'
    rwa [show n + ((-n2 : ℤ) : 𝕜) = m by push_cast; grind] at this
  have v0' := L.pow.ne_zero _ _ h2
  have h5 := L.pow.pow_add_int (c + d * I.cos (e + f * x)) m n2 v0'
  rw [show m + (n2 : 𝕜) = n by grind] at h5
  have h6 := L.pow.pow_int (c + d * I.cos (e + f * x)) n2
  have h7 := L.pow.int_defined (c + d * I.cos (e + f * x)) n2 v0'
  rw [← hn2] at h6 h7
  have h3 : (a + b * I.cos (e + f * x)) * (c + d * I.cos (e + f * x)) =
      a * c * I.sin (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, h4⟩ := L.conjugate_pow_mul_eq_of_product_eq_square (K := K) hj h1 h2
    (fun h => hn ▸ L.pow.int_defined _ _ h) (by grind) h3
  rw [mul_zpow] at h4
  have a1 := L.pow.pow_int a j
  have a2 := L.pow.pow_int c j
  have a3 := L.pow.int_defined a j (by grind)
  have a4 := L.pow.int_defined c j (by grind)
  rw [← hj] at a1 a2 a3 a4
  have a5 := L.alg.ne_zero _ _ d4
  have l := logDeriv_eq_half_sum_of_conjugate_product (s' := -I.sin (e + f * x) * f) (w' := I.cos (e + f * x) * f)
    (b := b) (d := d) u0 v0 w0 h3 (by grind)
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.heads rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.heads], fun E _ => rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.heads rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting.heads], fun E _ => rubi04_07_09Rule091LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
