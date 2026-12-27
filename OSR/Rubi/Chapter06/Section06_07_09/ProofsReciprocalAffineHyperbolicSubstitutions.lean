module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules029To050WithProductsOfHyperbolicFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Hyperbolic powers under reciprocal affine substitutions -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower

/-- The reciprocal change of variable needs only the written nonzero divisor. -/
def rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor : CalculusRule := { rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution with
  id := "integration.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor"
  conditions := [.ne (.var "d") (.int 0)] }

/-- The reciprocal change of variable needs only the written nonzero divisor. -/
def rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor : CalculusRule := { rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution with
  id := "integration.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor"
  conditions := [.ne (.var "d") (.int 0)] }

/-- The change of variable never splits or differentiates the hyperbolic power. -/
private theorem reciprocal_hyperbolic_substitutions {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
  (SubstitutionHoldsForAllExponents I P "x" rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor.conditions rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor.body
      rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor.result rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor.integrals rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor.substs) ∧
  (SubstitutionHoldsForAllExponents I P "x" rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor.conditions rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor.body
      rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor.result rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor.integrals rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor.substs) := by
  constructor <;>
  · refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc => ?_
    have hd : env "d" ≠ 0 := by
      simpa [evalWithPowers] using (hc (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor, rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor])).2.2
    refine ⟨- (env "d")⁻¹, fun x => (env "c" + env "d" * x)⁻¹, fun x hF => ?_⟩
    have hD (env' : String → 𝕜) (he : AssignmentsAgreeExceptAt env env' "x" "I1") : env' "d" = env "d" :=
      he "d" (by decide) (by decide)
    simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor, rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor, rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution, rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hD] at hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at hd hD hF ⊢
    have hz := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.1.1
    have hg : HasStrictDerivAt (fun v => (c + d * v)⁻¹) (-d / (c + d * x)^2) x := by
      have h := (hasStrictDerivAt_inv hz).comp x (((hasStrictDerivAt_id x).const_mul d).const_add c)
      exact h.congr_deriv (by simp only [div_eq_mul_inv, neg_mul, mul_neg, mul_one, neg_inj, mul_comm])
    refine ⟨hF.1.1, ?_, ⟨⟨hF.1.2, hF.2⟩, .inl hz⟩, _, hg, ?_, ?_⟩
    · intro env' he _
      exact by rw [hD env' he]; exact ⟨.inl hd, rfl⟩
    · exact div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero 2 hz)
    · generalize P.pow _ n = z
      field_simp

/-- The reciprocal substitution over the reals. -/
theorem rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_real : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .real :=
  (reciprocal_hyperbolic_substitutions PowerDerivativeLaws.real).1

/-- The reciprocal substitution over the complexes. -/
theorem rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_complex : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  (reciprocal_hyperbolic_substitutions PowerDerivativeLaws.complex).1

/-- The reciprocal substitution over the reals. -/
theorem rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_real : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .real :=
  (reciprocal_hyperbolic_substitutions PowerDerivativeLaws.real).2

/-- The reciprocal substitution over the complexes. -/
theorem rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor_holds_complex : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionWithReciprocalDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  (reciprocal_hyperbolic_substitutions PowerDerivativeLaws.complex).2

end OSR.Rubi
