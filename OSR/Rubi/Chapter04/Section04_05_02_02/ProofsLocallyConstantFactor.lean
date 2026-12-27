module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 4.5.2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting.conditions rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting.body rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting.result rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m at *
  obtain ⟨q1, q2, ⟨j, hj⟩, hc⟩ := hc
  obtain ⟨⟨d0, d1, h1⟩, d2, h2⟩ := hF
  have s := L.fn.sq (e + f * x)
  have n0 := L.fn.csc_ne _ d1
  have e1 := L.fn.csc_eq (e + f * x)
  have e2 := L.fn.cot_eq (e + f * x)
  have h3 : (a + b * I.fn .csc (e + f * x)) * (c + d * I.fn .csc (e + f * x)) =
      -1 * a * c * I.fn .cot (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, r1, r2, h4, h5, h6⟩ := L.conjugate_pow_mul_eq_div_roots_half_integer hj h1 h2 (by grind) h3
  have d3 := L.fn.cot_of _ n0
  have d4 := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have d5 := FunctionHasDerivativeAt.cot L.fn d3 rfl
  have l := logDeriv_eq_half_sum_of_conjugate_product (s' := -(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f)
    (w' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) (b := b) (d := d) u0 v0 w0 h3 (by
      have q3 : b * d = -1 * a * c :=
        mul_left_cancel₀ (show a ≠ 0 by grind) (by linear_combination b * q1 + c * q2)
      have q4 : I.fn .cot (e + f * x) ^ 2 = I.fn .csc (e + f * x) ^ 2 - 1 := by
        rw [e1, e2]; field_simp; linear_combination s
      linear_combination (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f) * q1 -
        2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * q3 -
        2 * a * c * I.fn .cot (e + f * x) * f * q4)
  clear s n0 e1 e2 h3 q1 q2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting_holds_real : rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.real)

theorem rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting_holds_complex : rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_02Rule010CscTimesTwoPowersOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.complex)

theorem rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting.conditions rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting.body rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting.result rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, ⟨j, hj⟩, hc⟩ := hc
  obtain ⟨⟨d0, d1, h1⟩, d2, h2⟩ := hF
  have s := L.fn.sq (e + f * x)
  have n0 := L.fn.csc_ne _ d1
  have e1 := L.fn.csc_eq (e + f * x)
  have e2 := L.fn.cot_eq (e + f * x)
  have h3 : (a + b * I.fn .csc (e + f * x)) * (c + d * I.fn .csc (e + f * x)) =
      -1 * a * c * I.fn .cot (e + f * x) ^ 2 := by grind
  obtain ⟨u0, v0, w0, r1, r2, h4, h5, h6⟩ := L.conjugate_pow_mul_eq_div_roots_half_integer hj h1 h2 (by grind) h3
  have d3 := L.fn.cot_of _ n0
  have d4 := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have d5 := FunctionHasDerivativeAt.cot L.fn d3 rfl
  have l := logDeriv_eq_half_sum_of_conjugate_product (s' := -(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f)
    (w' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) (b := b) (d := d) u0 v0 w0 h3 (by
      have q3 : b * d = -1 * a * c :=
        mul_left_cancel₀ (show a ≠ 0 by grind) (by linear_combination b * q1 + c * q2)
      have q4 : I.fn .cot (e + f * x) ^ 2 = I.fn .csc (e + f * x) ^ 2 - 1 := by
        rw [e1, e2]; field_simp; linear_combination s
      linear_combination (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f) * q1 -
        2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * q3 -
        2 * a * c * I.fn .cot (e + f * x) * f * q4)
  clear s n0 e1 e2 h3 q1 q2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_real : rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.real)

theorem rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex : rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_02Rule014CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.complex)

end OSR.Rubi
