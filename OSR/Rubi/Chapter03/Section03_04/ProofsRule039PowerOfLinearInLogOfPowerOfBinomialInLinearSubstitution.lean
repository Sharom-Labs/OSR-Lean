module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.ProofsRules028To040
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.x rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.conditions
        rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.body rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.result rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.integrals
        rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0
  refine ⟨fun _ => ((env "g"))⁻¹, fun v => (env "f") + (env "g") * v, fun v hF => ?_⟩
  simp only [rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "g" (by decide) (by decide)]; exact h0,
    hE "g" (by decide) (by decide)⟩, by
        tauto, (env "g"), by simpa using (hasStrictDerivAt_id v).const_mul (env "g"), h0, ?_⟩
  field_simp

theorem rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_complex : rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_04Rule039PowerOfLinearInLogOfPowerOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

end OSR.Rubi
