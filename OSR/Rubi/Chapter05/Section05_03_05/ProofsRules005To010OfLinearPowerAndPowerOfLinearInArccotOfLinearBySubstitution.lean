module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.ProofsRules005To006OfLinearPowerBySubstitution
public import OSR.Rubi.Chapter05.Section05_03_05.ProofsRules010To020WithPowersOfLinearInArccotOrArctanOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.x rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions
        rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals
        rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hq h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : (env "f") * ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h0]; linear_combination -hq
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.x rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions
        rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals
        rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hq h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : (env "f") * ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h0]; linear_combination -hq
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.x rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions
        rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals
        rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : ((env "d") * (env "e") + -((env "c") * (env "f"))) * ((env "d"))⁻¹ + (env "f") *
      ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v := by
    field_simp; ring
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

end OSR.Rubi
