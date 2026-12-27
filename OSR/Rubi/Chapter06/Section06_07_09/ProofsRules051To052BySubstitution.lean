module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules051To096WithHyperbolicFunctionsOfOtherArguments
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: `sinh(e (a + b x)/(c + d x))^n` with the substitution `y = 1/(c + d x)`, for all `n` -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution_holds_of_laws (L : InterpretationLaws I P) : SubstitutionHoldsForAllExponents I P "x" rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution.conditions
    rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution.body rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution.result rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution.integrals rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ?_
  simp [rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, L.pow.pow_neg_one, L.pow.pow_ofNat, L.sinh_defined,
    L.cosh_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  have H0 : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 := h1.mono fun v hv => hv.elim id (L.pow.ne_zero _ _)
  have arg : ∀ v, c + d * v ≠ 0 →
      b * e * d⁻¹ + -(e * (b * c + -(a * d)) * (c + d * v)⁻¹ * d⁻¹) = e * (a + b * v) * (c + d * v)⁻¹ := by
    intro v hv
    field_simp
    ring
  have t0 := H0.self_of_nhds
  refine ⟨h1, -d⁻¹, -d * ((c + d * t) ^ 2)⁻¹, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((hasStrictDerivAt_inv t0).comp t (hasStrictDerivAt_affine c d t)).congr_deriv (by ring)
  · simp [hcs, t0]
  · refine ⟨.inl hcs, ?_⟩
    filter_upwards [H0, h2] with v hv h
    rwa [arg v hv]
  · filter_upwards [H0] with v hv
    exact .inl hv
  · rw [arg t t0]
    generalize P.pow (I.fn .sinh (e * (a + b * t) * (c + d * t)⁻¹)) n = Z
    field_simp
  · intro Φ v
    exact ⟨.inl hcs, by ring⟩

theorem rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution_holds_real : rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution_holds_of_laws .real

theorem rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitution_holds_of_laws .complex

theorem rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution_holds_of_laws (L : InterpretationLaws I P) : SubstitutionHoldsForAllExponents I P "x" rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution.conditions
    rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution.body rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution.result rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution.integrals rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ?_
  simp [rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, L.pow.pow_neg_one, L.pow.pow_ofNat, L.sinh_defined,
    L.cosh_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  have H0 : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 := h1.mono fun v hv => hv.elim id (L.pow.ne_zero _ _)
  have arg : ∀ v, c + d * v ≠ 0 →
      b * e * d⁻¹ + -(e * (b * c + -(a * d)) * (c + d * v)⁻¹ * d⁻¹) = e * (a + b * v) * (c + d * v)⁻¹ := by
    intro v hv
    field_simp
    ring
  have t0 := H0.self_of_nhds
  refine ⟨h1, -d⁻¹, -d * ((c + d * t) ^ 2)⁻¹, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((hasStrictDerivAt_inv t0).comp t (hasStrictDerivAt_affine c d t)).congr_deriv (by ring)
  · simp [hcs, t0]
  · refine ⟨.inl hcs, ?_⟩
    filter_upwards [H0, h2] with v hv h
    rwa [arg v hv]
  · filter_upwards [H0] with v hv
    exact .inl hv
  · rw [arg t t0]
    generalize P.pow (I.fn .cosh (e * (a + b * t) * (c + d * t)⁻¹)) n = Z
    field_simp
  · intro Φ v
    exact ⟨.inl hcs, by ring⟩

theorem rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution_holds_real : rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution_holds_of_laws .real

theorem rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitution_holds_of_laws .complex

end

end OSR.Rubi
