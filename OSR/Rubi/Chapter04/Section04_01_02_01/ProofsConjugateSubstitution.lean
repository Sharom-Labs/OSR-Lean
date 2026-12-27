module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
public import OSR.Toolkit.ShiftedRootQuotient
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.2.1: arcsine substitutions with a^2 = b^2 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (Q : ShiftedRootQuotientLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution.conditions rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution.body rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution.result rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution.integrals rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc h0 ⊢
  slope_values [rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, ⟨-, hd⟩, a0, b0, f0, d0⟩ := hc
  refine ⟨-2 * f⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hX, hD, y0⟩ := hF
  have q := L.fn.sq (e + f * x)
  have D0 : d * I.sin (e + f * x) ≠ 0 := fun h => y0 ((pow_eq_zero_iff two_ne_zero).1 ((L.root_sq _ hD).trans h))
  have X0 : a + b * I.sin (e + f * x) ≠ 0 := by
    intro h
    refine Q.neg_one ?_
    have : d * I.sin (e + f * x) = -1 := by
      rw [hd]
      linear_combination (norm := (field_simp; ring)) (b⁻¹ ^ 2) * h1 + (a * b⁻¹ ^ 2) * h - 2 * (b⁻¹ ^ 2) * h1
    rwa [this] at hD
  have R2 := L.root_sq _ hX
  have R0 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => X0 (by rw [← R2, h]; ring)
  have e1 : 1 + -1 * (b * I.cos (e + f * x) * (I.root (a + b * I.sin (e + f * x)) 2)⁻¹) ^ 2 * a⁻¹ = d * I.sin (e + f * x) := by
    rw [mul_pow, mul_pow, inv_pow, R2, hd]
    linear_combination (norm := (field_simp; ring)) (-b ^ 2 / (a * (a + b * I.sin (e + f * x)))) * q + ((b - a * I.sin (e + f * x) - b * I.sin (e + f * x) ^ 2) / (a * b * (a + b * I.sin (e + f * x)))) * h1
  have hRi : (I.root (a + b * I.sin (e + f * x)) 2)⁻¹ = I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ X0]
    nth_rewrite 2 [← R2]
    field_simp
  have hR2 : I.root (a + b * I.sin (e + f * x)) 2 ^ (-2 : ℤ) = (a + b * I.sin (e + f * x))⁻¹ := by
    rw [zpow_neg, zpow_ofNat, R2]
  have e2 : b * (-I.sin (e + f * x) * f) * (I.root (a + b * I.sin (e + f * x)) 2)⁻¹ + b * I.cos (e + f * x) * (-1 * I.root (a + b * I.sin (e + f * x)) 2 ^ (-2 : ℤ) * (2⁻¹ * (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))⁻¹) * (b * (I.cos (e + f * x) * f)))) =
      -(f * I.root (a + b * I.sin (e + f * x)) 2 * 2⁻¹) := by
    rw [hR2, hRi]
    linear_combination (norm := (field_simp; ring)) (f * I.root (a + b * I.sin (e + f * x)) 2 / (2 * (a + b * I.sin (e + f * x)) ^ 2)) * h1 - (f * I.root (a + b * I.sin (e + f * x)) 2 * b ^ 2 / (2 * (a + b * I.sin (e + f * x)) ^ 2)) * q
  rw [e1, e2]
  refine ⟨⟨⟨hX, R0⟩, X0⟩, ⟨⟨a0, hD⟩, y0⟩, f0, rfl, ?_, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero f0 R0) (inv_ne_zero two_ne_zero))⟩
  field_simp

theorem rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution .real := rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real (shiftedRootQuotientLaws_real (E := .none))

theorem rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule041SqrtOfLinearInSinOverSqrtSinSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex (shiftedRootQuotientLaws_complex (E := .none))

theorem rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (Q : ShiftedRootQuotientLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution.conditions rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution.body rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution.result rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution.integrals rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc h0 ⊢
  slope_values [rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, ⟨-, hd⟩, ha, b0, f0, d0⟩ := hc
  have a0 := (L.root_of_pos _ ha).2
  have ra := (L.root_of_pos _ ha).1
  have r2 := L.root_of_pos _ Q.two
  refine ⟨-1 * I.root 2 2 * (I.root a 2 * f)⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hX, hD⟩, n0⟩ := hF
  have q := L.fn.sq (e + f * x)
  have x0 := left_ne_zero_of_mul n0
  have y0 := right_ne_zero_of_mul n0
  have R2 := L.root_sq _ hX
  have D2 := L.root_sq _ hD
  have A2 := L.root_sq _ ra
  have T2 := L.root_sq _ r2.1
  have ra0 : I.root a 2 ≠ 0 := fun h => a0 (by rw [← A2, h]; ring)
  have rt0 : I.root 2 2 ≠ 0 := fun h => r2.2 (by rw [← T2, h]; ring)
  have X0 : a + b * I.sin (e + f * x) ≠ 0 := by rw [← R2]; exact pow_ne_zero 2 x0
  have D0 : d * I.sin (e + f * x) ≠ 0 := by rw [← D2]; exact pow_ne_zero 2 y0
  have eX : a + b * I.sin (e + f * x) = a * (1 + d * I.sin (e + f * x)) := by
    rw [hd]; linear_combination (norm := (field_simp; ring)) (-I.sin (e + f * x) / b) * h1
  obtain ⟨hV, mV⟩ := Q.mul _ _ ha (eX ▸ hX)
  have V0 : 1 + d * I.sin (e + f * x) ≠ 0 := right_ne_zero_of_mul (eX ▸ X0)
  obtain ⟨hZ, mZ⟩ := Q.quotient _ hD D0 hV V0
  have V2 := L.root_sq _ hV
  have v0 : I.root (1 + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => V0 (by rw [← V2, h]; ring)
  have e1 : 1 + -1 * (b * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹) ^ 2 = 2 * (d * I.sin (e + f * x)) * (1 + d * I.sin (e + f * x))⁻¹ := by
    have e3 : (1 + d * I.sin (e + f * x))⁻¹ = a * (a + b * I.sin (e + f * x))⁻¹ := by rw [eX, mul_inv, mul_inv_cancel_left₀ a0]
    rw [e3, hd]
    linear_combination (norm := (field_simp; ring)) (-b ^ 2 / (a + b * I.sin (e + f * x)) ^ 2) * q + ((b - 2 * a * I.sin (e + f * x) - 2 * b * I.sin (e + f * x) ^ 2) / (b * (a + b * I.sin (e + f * x)) ^ 2)) * h1
  have e2 : b * (-I.sin (e + f * x) * f) * (a + b * I.sin (e + f * x))⁻¹ + b * I.cos (e + f * x) * (-1 * (a + b * I.sin (e + f * x)) ^ (-2 : ℤ) * (b * (I.cos (e + f * x) * f))) = -(f * a * (a + b * I.sin (e + f * x))⁻¹) := by
    rw [zpow_neg, zpow_ofNat]
    linear_combination (norm := (field_simp; ring)) (-f * b ^ 2 / (a + b * I.sin (e + f * x)) ^ 2) * q + (f / (a + b * I.sin (e + f * x)) ^ 2) * h1
  have Z1 : I.root (2 * (d * I.sin (e + f * x)) * (1 + d * I.sin (e + f * x))⁻¹) 2 = I.root 2 2 * I.root (d * I.sin (e + f * x)) 2 * (I.root (1 + d * I.sin (e + f * x)) 2)⁻¹ := by
    rw [← mZ, mul_inv_cancel_right₀ v0]
  rw [e1, e2]
  have Z0 : I.root (2 * (d * I.sin (e + f * x)) * (1 + d * I.sin (e + f * x))⁻¹) 2 ≠ 0 := by
    rw [Z1]; exact mul_ne_zero (mul_ne_zero rt0 y0) (inv_ne_zero v0)
  refine ⟨X0, ⟨hZ, Z0⟩, ⟨r2.1, ra, mul_ne_zero ra0 f0⟩, rfl, ?_, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero f0 a0) (inv_ne_zero X0))⟩
  have mX : I.root (a + b * I.sin (e + f * x)) 2 = I.root a 2 * I.root (1 + d * I.sin (e + f * x)) 2 := by rw [← mV, ← eX]
  have hX2 : a + b * I.sin (e + f * x) = (I.root a 2 * I.root (1 + d * I.sin (e + f * x)) 2) ^ 2 := by rw [← mX, R2]
  rw [Z1, mX, hX2]
  generalize I.root (1 + d * I.sin (e + f * x)) 2 = V at *
  generalize I.root (d * I.sin (e + f * x)) 2 = Y at *
  generalize I.root 2 2 = T at *
  generalize I.root a 2 = A at *
  rw [← A2]
  field_simp

theorem rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution .real := rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real (shiftedRootQuotientLaws_real (E := .none))

theorem rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule048OneOverProductOfSqrtOfLinearInSinAndSqrtSinSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex (shiftedRootQuotientLaws_complex (E := .none))

end OSR.Rubi
