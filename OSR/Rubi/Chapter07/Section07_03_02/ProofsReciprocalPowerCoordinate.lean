module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Inverting the power coordinate in inverse hyperbolic weights -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- At every point where `x^n` is defined, `x^(-n)` is its reciprocal. -/
private theorem inverse_power_coordinate {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {x n : 𝕜}
    (h : P.powDefined x n) : P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ := by
  have h' := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K A (-1) 0 0 (-n) h h (by push_cast; ring)
  simpa using h'

/-- Rewrite the inverse hyperbolic weight with the reciprocal coordinate, where the original expression is defined. -/
def rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower : CalculusRule :=
  { rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with
    id := "integration.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower"
    conditions := [.ne (.var "c") (.int 0)]
    description := "Rewrite with the reciprocal power without restricting the exponents" }

private theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower.conditions
      rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower.body rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower.result
      rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower, rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  simp only [mul_inv_rev, inv_inv]
  have hEq (x : 𝕜) (h : P.powDefined x n) : c * (P.pow x (-n))⁻¹ = c * P.pow x n := by
    rw [(inverse_power_coordinate K al h).2, inv_inv]
  have hd := hbb.mono fun _ h => (inverse_power_coordinate K al h).1
  refine ⟨⟨hba, ⟨⟨⟨hd, Or.inl hcs⟩,
    hd.mono fun _ h => Or.inl ⟨al.ne_zero _ _ h, inv_ne_zero hcs⟩⟩, ?_⟩, ?_⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · filter_upwards [hbb, hbc] with x hb hc
    rwa [hEq x hb]
  · filter_upwards [hbb, hbd] with x hb hp
    rwa [hEq x hb]
  · rw [hEq t hbb.self_of_nhds]


theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower_holds_real : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower.HoldsForAllExponents .real :=
  rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower_holds_complex : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithReciprocalPower_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- Rewrite the inverse hyperbolic weight with the reciprocal coordinate, where the original expression is defined. -/
def rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower : CalculusRule :=
  { rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting with
    id := "integration.rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower"
    conditions := []
    description := "Rewrite with the reciprocal power without restricting the exponents" }

private theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower.conditions
      rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower.body rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower.result
      rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower, rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  have hEq (x : 𝕜) (h : P.powDefined x n) : P.pow x (-n) * c⁻¹ = (c * P.pow x n)⁻¹ := by
    rw [(inverse_power_coordinate K al h).2, mul_inv_rev]
  have c0 : c ≠ 0 := (hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h).1
  refine ⟨⟨hba, ⟨⟨hbb.mono (fun _ h => (inverse_power_coordinate K al h).1), Or.inl c0⟩,
    ?_⟩, ?_⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · filter_upwards [hbb, hbd] with x hb hd
    rwa [hEq x hb]
  · filter_upwards [hbb, hbe] with x hb he
    rwa [hEq x hb]
  · rw [hEq t hbb.self_of_nhds]


theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower_holds_real : rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower.HoldsForAllExponents .real :=
  rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower_holds_complex : rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithReciprocalPower_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    PowerAlgebraLaws.complex


end OSR.Rubi
