module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: weighted affine substitutions without exponent tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions : CalculusRule := { rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution with
  id := "integration.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:5"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "d") (.int 0)] }

def rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.x rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.conditions
        rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.body rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.result rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.integrals
        rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hq h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : (env "f") * ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h0]; linear_combination -hq
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.heads rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.heads],
    fun E _ => rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions_holds_of_laws_subst (.realWithHeads E)⟩

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.heads rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions.heads],
    fun E _ => rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithDenominatorConditions_holds_of_laws_subst (.complexWithHeads E)⟩

def rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions : CalculusRule := { rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution with
  id := "integration.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:6"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "d") (.int 0)] }

def rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.x rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.conditions
        rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.body rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.result rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.integrals
        rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hq h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : (env "f") * ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h0]; linear_combination -hq
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.heads rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.heads],
    fun E _ => rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions_holds_of_laws_subst (.realWithHeads E)⟩

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.heads rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions.heads],
    fun E _ => rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithDenominatorConditions_holds_of_laws_subst (.complexWithHeads E)⟩

def rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution with
  id := "integration.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:9"
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads : List HeadSemantics := []

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.x rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.conditions
        rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.body rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.result rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.integrals
        rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : ((env "d") * (env "e") + -((env "c") * (env "f"))) * ((env "d"))⁻¹ + (env "f") *
      ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v := by
    field_simp; ring
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads],
    fun E _ => rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst (.realWithHeads E)⟩

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads],
    fun E _ => rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst (.complexWithHeads E)⟩

def rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution with
  id := "integration.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:10"
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads : List HeadSemantics := []

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.x rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.conditions
        rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.body rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.result rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.integrals
        rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : ((env "d") * (env "e") + -((env "c") * (env "f"))) * ((env "d"))⁻¹ + (env "f") *
      ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v := by
    field_simp; ring
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads],
    fun E _ => rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst (.realWithHeads E)⟩

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads],
    fun E _ => rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_of_laws_subst (.complexWithHeads E)⟩

def rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions : CalculusRule := { rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase with
  id := "integration.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:9"
  conditions := [.eq (.var "d") (.int 0)] }

def rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions_holds_of_laws (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.conditions rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.body rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.result rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.integrals := by
  intro env hc t hF
  simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase, powerOfAPlusBTimesFunction, powerMOfLinearEF, linearExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  obtain ⟨hA, hB, hC⟩ := hF
  refine ⟨hA, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · exact ⟨hB.self_of_nhds, hC.self_of_nhds⟩
  · exact (hΦ.const_mul _).congr_deriv (mul_comm ..)

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.heads rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions_holds_of_laws (.realWithHeads E)⟩

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.heads rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCaseWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)⟩

end OSR.Rubi
