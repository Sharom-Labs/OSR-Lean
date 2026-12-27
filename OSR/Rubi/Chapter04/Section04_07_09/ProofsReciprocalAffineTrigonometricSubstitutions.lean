module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Trigonometric powers under reciprocal affine substitutions -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower

/-- The reciprocal change of variable needs only the written nonzero divisor. -/
def rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor : CalculusRule := { rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution with
  id := "integration.rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor"
  conditions := [.ne (.var "d") (.int 0)] }

/-- The reciprocal affine change of variable, without selection tests on its exponent. -/
theorem rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor.conditions rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor.body
      rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor.result rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor.integrals rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor.substs := by
  refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc => ?_
  have hd : env "d" ≠ 0 := by
    simpa [evalWithPowers] using (hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor])).2.2
  refine ⟨- (env "d")⁻¹, fun x => (env "c" + env "d" * x)⁻¹, fun x hF => ?_⟩
  have hD (env' : String → 𝕜) (he : AssignmentsAgreeExceptAt env env' "x" "I1") : env' "d" = env "d" :=
    he "d" (by decide) (by decide)
  simp [rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor, rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitution, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hD] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at hd hD hF ⊢
  have hz := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.1
  have hg : HasStrictDerivAt (fun v => (c + d * v)⁻¹) (-d / (c + d * x)^2) x := by
    have h := (hasStrictDerivAt_inv hz).comp x (((hasStrictDerivAt_id x).const_mul d).const_add c)
    exact h.congr_deriv (by simp only [div_eq_mul_inv, neg_mul, mul_neg, mul_one, neg_inj, mul_comm])
  refine ⟨hF.1, ?_, ⟨hF.2, .inl hz⟩, _, hg, ?_, ?_⟩
  · intro env' he _
    exact by rw [hD env' he]; exact ⟨.inl hd, rfl⟩
  · exact div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero 2 hz)
  · generalize P.pow _ n = z
    field_simp

/-- The reciprocal substitution over the reals. -/
theorem rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_real : rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .real :=
  rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_of_laws PowerDerivativeLaws.real

/-- The reciprocal substitution over the complexes. -/
theorem rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_complex : rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule047PowerOfSinOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_of_laws PowerDerivativeLaws.complex

/-- The reciprocal change of variable needs only the written nonzero divisor. -/
def rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor : CalculusRule := { rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution with
  id := "integration.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor"
  conditions := [.ne (.var "d") (.int 0)] }

/-- The reciprocal affine change of variable, without selection tests on its exponent. -/
theorem rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor.conditions rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor.body
      rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor.result rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor.integrals rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor.substs := by
  refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc => ?_
  have hd : env "d" ≠ 0 := by
    simpa [evalWithPowers] using (hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor])).2.2
  refine ⟨- (env "d")⁻¹, fun x => (env "c" + env "d" * x)⁻¹, fun x hF => ?_⟩
  have hD (env' : String → 𝕜) (he : AssignmentsAgreeExceptAt env env' "x" "I1") : env' "d" = env "d" :=
    he "d" (by decide) (by decide)
  simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor, rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hD] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at hd hD hF ⊢
  have hz := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.1
  have hg : HasStrictDerivAt (fun v => (c + d * v)⁻¹) (-d / (c + d * x)^2) x := by
    have h := (hasStrictDerivAt_inv hz).comp x (((hasStrictDerivAt_id x).const_mul d).const_add c)
    exact h.congr_deriv (by simp only [div_eq_mul_inv, neg_mul, mul_neg, mul_one, neg_inj, mul_comm])
  refine ⟨hF.1, ?_, ⟨hF.2, .inl hz⟩, _, hg, ?_, ?_⟩
  · intro env' he _
    exact by rw [hD env' he]; exact ⟨.inl hd, rfl⟩
  · exact div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero 2 hz)
  · generalize P.pow _ n = z
    field_simp

/-- The reciprocal substitution over the reals. -/
theorem rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_real : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .real :=
  rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_of_laws PowerDerivativeLaws.real

/-- The reciprocal substitution over the complexes. -/
theorem rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_complex : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_of_laws PowerDerivativeLaws.complex

/-- The reciprocal change of variable needs only the written nonzero divisor. -/
def rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor : CalculusRule := { rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution with
  id := "integration.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor"
  conditions := [.ne (.var "d") (.int 0)] }

/-- The reciprocal affine change of variable, without selection tests on its exponent. -/
theorem rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.conditions rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.body
      rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.result rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.integrals rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.substs := by
  refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc => ?_
  have hd : env "d" ≠ 0 := by
    simpa [evalWithPowers] using (hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor])).2.2
  refine ⟨- (env "d")⁻¹, fun x => (env "c" + env "d" * x)⁻¹, fun x hF => ?_⟩
  have hD (env' : String → 𝕜) (he : AssignmentsAgreeExceptAt env env' "x" "I1") : env' "d" = env "d" :=
    he "d" (by decide) (by decide)
  simp [rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor, rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitution, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hD] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "b" = b, env "e" = e at hd hD hF ⊢
  have hz := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.1
  have hg : HasStrictDerivAt (fun v => (c + d * v)⁻¹) (-d / (c + d * x)^2) x := by
    have h := (hasStrictDerivAt_inv hz).comp x (((hasStrictDerivAt_id x).const_mul d).const_add c)
    exact h.congr_deriv (by simp only [div_eq_mul_inv, neg_mul, mul_neg, mul_one, neg_inj, mul_comm])
  have hphase : b * e * d⁻¹ + -(e * (b * c + -(a * d)) * (c + d * x)⁻¹ * d⁻¹) =
      e * (a + b * x) * (c + d * x)⁻¹ := by
    field_simp
    ring
  rw [hphase]
  refine ⟨hF.1, ?_, ⟨⟨.inl hd, hF.2⟩, .inl hz⟩, _, hg, ?_, ?_⟩
  · intro env' he _
    exact by rw [hD env' he]; exact ⟨.inl hd, rfl⟩
  · exact div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero 2 hz)
  · generalize P.pow _ n = z
    field_simp

/-- The reciprocal substitution over the reals. -/
theorem rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_real : rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .real :=
  rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_of_laws PowerDerivativeLaws.real

/-- The reciprocal substitution over the complexes. -/
theorem rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_complex : rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_of_laws PowerDerivativeLaws.complex

/-- The reciprocal change of variable needs only the written nonzero divisor. -/
def rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor : CalculusRule := { rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution with
  id := "integration.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor"
  conditions := [.ne (.var "d") (.int 0)] }

/-- The reciprocal affine change of variable, without selection tests on its exponent. -/
theorem rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.conditions rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.body
      rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.result rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.integrals rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.substs := by
  refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc => ?_
  have hd : env "d" ≠ 0 := by
    simpa [evalWithPowers] using (hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor])).2.2
  refine ⟨- (env "d")⁻¹, fun x => (env "c" + env "d" * x)⁻¹, fun x hF => ?_⟩
  have hD (env' : String → 𝕜) (he : AssignmentsAgreeExceptAt env env' "x" "I1") : env' "d" = env "d" :=
    he "d" (by decide) (by decide)
  simp [rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor, rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitution, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hD] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "b" = b, env "e" = e at hd hD hF ⊢
  have hz := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.1
  have hg : HasStrictDerivAt (fun v => (c + d * v)⁻¹) (-d / (c + d * x)^2) x := by
    have h := (hasStrictDerivAt_inv hz).comp x (((hasStrictDerivAt_id x).const_mul d).const_add c)
    exact h.congr_deriv (by simp only [div_eq_mul_inv, neg_mul, mul_neg, mul_one, neg_inj, mul_comm])
  have hphase : b * e * d⁻¹ + -(e * (b * c + -(a * d)) * (c + d * x)⁻¹ * d⁻¹) =
      e * (a + b * x) * (c + d * x)⁻¹ := by
    field_simp
    ring
  rw [hphase]
  refine ⟨hF.1, ?_, ⟨⟨.inl hd, hF.2⟩, .inl hz⟩, _, hg, ?_, ?_⟩
  · intro env' he _
    exact by rw [hD env' he]; exact ⟨.inl hd, rfl⟩
  · exact div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero 2 hz)
  · generalize P.pow _ n = z
    field_simp

/-- The reciprocal substitution over the reals. -/
theorem rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_real : rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .real :=
  rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_of_laws PowerDerivativeLaws.real

/-- The reciprocal substitution over the complexes. -/
theorem rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_complex : rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionWithReciprocalDivisor_holds_of_laws PowerDerivativeLaws.complex

end OSR.Rubi
