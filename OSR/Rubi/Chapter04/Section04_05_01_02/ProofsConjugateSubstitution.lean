module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
public import OSR.Toolkit.ShiftedRootQuotient
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.5.1.2: arcsinh substitutions with a^2 = b^2 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (Q : ShiftedRootQuotientLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution.conditions rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution.body rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution.result rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution.integrals rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc h0 ⊢
  slope_values [rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, ⟨-, hG⟩, a0, b0, f0, d0⟩ := hc
  refine ⟨-2 * a * (b * f)⁻¹ * I.root (a * d * b⁻¹) 2, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hs, hX⟩, -, hD⟩ := hF
  have s0 := L.fn.csc_ne _ hs
  have q : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    have := L.fn.sq (e + f * x)
    field_simp
    linear_combination -this
  have u0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have hc' := L.fn.cot_of _ s0
  have G1 := L.root_of_pos _ hG
  have eD : d * I.fn .csc (e + f * x) = a * d * b⁻¹ * (b * I.fn .csc (e + f * x) * a⁻¹) := by field_simp
  obtain ⟨hY, mY⟩ := Q.mul _ _ hG (eD ▸ hD)
  have Y0 : b * I.fn .csc (e + f * x) * a⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero b0 u0) (inv_ne_zero a0)
  have X0 : a + b * I.fn .csc (e + f * x) ≠ 0 := by
    intro h
    refine Q.neg_one ?_
    have : b * I.fn .csc (e + f * x) * a⁻¹ = -1 := by linear_combination (norm := (field_simp; ring)) a⁻¹ * h
    rwa [this] at hY
  have R2 := L.root_sq _ hX
  have Y2 := L.root_sq _ hY
  have y0 : I.root (b * I.fn .csc (e + f * x) * a⁻¹) 2 ≠ 0 := fun h => Y0 (by rw [← Y2, h]; ring)
  have R0 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => X0 (by rw [← R2, h]; ring)
  have e1 : 1 + (b * I.fn .cot (e + f * x) * (I.root (a + b * I.fn .csc (e + f * x)) 2)⁻¹) ^ 2 * a⁻¹ = b * I.fn .csc (e + f * x) * a⁻¹ := by
    rw [mul_pow, mul_pow, inv_pow, R2]
    linear_combination (norm := (field_simp; ring)) (-b ^ 2 / (a * (a + b * I.fn .csc (e + f * x)))) * q + (1 / (a * (a + b * I.fn .csc (e + f * x)))) * h1
  have hRi : (I.root (a + b * I.fn .csc (e + f * x)) 2)⁻¹ = I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ X0]
    nth_rewrite 2 [← R2]
    field_simp
  have hR2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ^ (-2 : ℤ) = (a + b * I.fn .csc (e + f * x))⁻¹ := by
    rw [zpow_neg, zpow_ofNat, R2]
  have e2 : b * (-(1 + I.fn .cot (e + f * x) ^ 2) * f) * (I.root (a + b * I.fn .csc (e + f * x)) 2)⁻¹ + b * I.fn .cot (e + f * x) * (-1 * I.root (a + b * I.fn .csc (e + f * x)) 2 ^ (-2 : ℤ) * (2⁻¹ * (I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))⁻¹) * (b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f)))) =
      -(I.fn .csc (e + f * x) * f * I.root (a + b * I.fn .csc (e + f * x)) 2 * 2⁻¹) := by
    rw [hR2, hRi, ← q]
    linear_combination (norm := (field_simp; ring)) (-f * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 * b ^ 2 / (2 * (a + b * I.fn .csc (e + f * x)) ^ 2)) * q + (f * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 / (2 * (a + b * I.fn .csc (e + f * x)) ^ 2)) * h1
  rw [e1, e2]
  refine ⟨⟨⟨hc', ⟨hs, hX⟩, R0⟩, FunctionHasDerivativeAt.cot L.fn hc' rfl, FunctionHasDerivativeAt.csc L.fn hs rfl, X0⟩, ⟨⟨a0, hY⟩, y0⟩, ⟨mul_ne_zero b0 f0, b0, G1.1⟩, rfl, ?_,
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero u0 f0) R0) (inv_ne_zero two_ne_zero))⟩
  rw [eD, mY]
  generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = R at *
  generalize I.root (a * d * b⁻¹) 2 = G at *
  generalize I.root (b * I.fn .csc (e + f * x) * a⁻¹) 2 = Y at *
  linear_combination (norm := (field_simp; ring)) (-(R * G / Y)) * Y2 - (I.fn .csc (e + f * x) * R * G / (a * b * Y)) * (-h1)

theorem rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution .real := rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real (shiftedRootQuotientLaws_real (E := .none))

theorem rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule015SqrtOfLinearInCscTimesSqrtCscSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex (shiftedRootQuotientLaws_complex (E := .none))

theorem rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (Q : ShiftedRootQuotientLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution.conditions rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution.body rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution.result rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution.integrals rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc h0 ⊢
  slope_values [rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, ⟨-, hd⟩, ha, d0, f0, b0⟩ := hc
  have a0 := (L.root_of_pos _ ha).2
  have ra := (L.root_of_pos _ ha).1
  have r2 := L.root_of_pos _ Q.two
  refine ⟨-1 * I.root 2 2 * I.root a 2 * (b * f)⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hs, hD⟩, ⟨-, hX⟩, x0⟩ := hF
  have s0 := L.fn.csc_ne _ hs
  have q : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    have := L.fn.sq (e + f * x)
    field_simp
    linear_combination -this
  have u0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have hc' := L.fn.cot_of _ s0
  have R2 := L.root_sq _ hX
  have D2 := L.root_sq _ hD
  have A2 := L.root_sq _ ra
  have T2 := L.root_sq _ r2.1
  have ra0 : I.root a 2 ≠ 0 := fun h => a0 (by rw [← A2, h]; ring)
  have rt0 : I.root 2 2 ≠ 0 := fun h => r2.2 (by rw [← T2, h]; ring)
  have X0 : a + b * I.fn .csc (e + f * x) ≠ 0 := by rw [← R2]; exact pow_ne_zero 2 x0
  have D0 : d * I.fn .csc (e + f * x) ≠ 0 := mul_ne_zero d0 u0
  have y0 : I.root (d * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => D0 (by rw [← D2, h]; ring)
  have hd' : d = a * b⁻¹ := by linear_combination hd
  have eX : a + b * I.fn .csc (e + f * x) = a * (1 + d * I.fn .csc (e + f * x)) := by
    rw [hd']; linear_combination (norm := (field_simp; ring)) (-I.fn .csc (e + f * x) / b) * h1
  obtain ⟨hV, mV⟩ := Q.mul _ _ ha (eX ▸ hX)
  have V0 : 1 + d * I.fn .csc (e + f * x) ≠ 0 := right_ne_zero_of_mul (eX ▸ X0)
  obtain ⟨hZ, mZ⟩ := Q.quotient _ hD D0 hV V0
  have V2 := L.root_sq _ hV
  have v0 : I.root (1 + d * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => V0 (by rw [← V2, h]; ring)
  have e1 : 1 + (b * I.fn .cot (e + f * x) * (a + b * I.fn .csc (e + f * x))⁻¹) ^ 2 = 2 * (d * I.fn .csc (e + f * x)) * (1 + d * I.fn .csc (e + f * x))⁻¹ := by
    have e3 : (1 + d * I.fn .csc (e + f * x))⁻¹ = a * (a + b * I.fn .csc (e + f * x))⁻¹ := by rw [eX, mul_inv, mul_inv_cancel_left₀ a0]
    rw [e3, hd']
    linear_combination (norm := (field_simp; ring)) (-b ^ 2 / (a + b * I.fn .csc (e + f * x)) ^ 2) * q + ((b - 2 * a * I.fn .csc (e + f * x) - 2 * b * I.fn .csc (e + f * x) ^ 2) / (b * (a + b * I.fn .csc (e + f * x)) ^ 2)) * h1
  have e2 : b * (-(1 + I.fn .cot (e + f * x) ^ 2) * f) * (a + b * I.fn .csc (e + f * x))⁻¹ + b * I.fn .cot (e + f * x) * (-1 * (a + b * I.fn .csc (e + f * x)) ^ (-2 : ℤ) * (b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))) = -(I.fn .csc (e + f * x) * f * a * (a + b * I.fn .csc (e + f * x))⁻¹) := by
    rw [zpow_neg, zpow_ofNat, ← q]
    linear_combination (norm := (field_simp; ring)) (-f * I.fn .csc (e + f * x) * b ^ 2 / (a + b * I.fn .csc (e + f * x)) ^ 2) * q + (f * I.fn .csc (e + f * x) / (a + b * I.fn .csc (e + f * x)) ^ 2) * h1
  have Z1 : I.root (2 * (d * I.fn .csc (e + f * x)) * (1 + d * I.fn .csc (e + f * x))⁻¹) 2 = I.root 2 2 * I.root (d * I.fn .csc (e + f * x)) 2 * (I.root (1 + d * I.fn .csc (e + f * x)) 2)⁻¹ := by
    rw [← mZ, mul_inv_cancel_right₀ v0]
  rw [e1, e2]
  have Z0 : I.root (2 * (d * I.fn .csc (e + f * x)) * (1 + d * I.fn .csc (e + f * x))⁻¹) 2 ≠ 0 := by
    rw [Z1]; exact mul_ne_zero (mul_ne_zero rt0 y0) (inv_ne_zero v0)
  refine ⟨⟨⟨hc', hs, X0⟩, FunctionHasDerivativeAt.cot L.fn hc' rfl, FunctionHasDerivativeAt.csc L.fn hs rfl⟩, ⟨hZ, Z0⟩, ⟨⟨r2.1, ra⟩, mul_ne_zero b0 f0⟩, rfl, ?_,
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero u0 f0) a0) (inv_ne_zero X0))⟩
  have mX : I.root (a + b * I.fn .csc (e + f * x)) 2 = I.root a 2 * I.root (1 + d * I.fn .csc (e + f * x)) 2 := by rw [← mV, ← eX]
  have hX2 : a + b * I.fn .csc (e + f * x) = (I.root a 2 * I.root (1 + d * I.fn .csc (e + f * x)) 2) ^ 2 := by rw [← mX, R2]
  rw [Z1, mX, hX2]
  generalize I.root (1 + d * I.fn .csc (e + f * x)) 2 = V at *
  generalize I.root (d * I.fn .csc (e + f * x)) 2 = Y at *
  generalize I.root 2 2 = W at *
  generalize I.root a 2 = A at *
  linear_combination (norm := (field_simp; ring)) (-1 / (A * V * Y)) * D2 - (I.fn .csc (e + f * x) / (A * V * Y)) * hd'

theorem rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution .real := rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real (shiftedRootQuotientLaws_real (E := .none))

theorem rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule021SqrtCscOverSqrtOfLinearInCscSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex (shiftedRootQuotientLaws_complex (E := .none))

end OSR.Rubi
