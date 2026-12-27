module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules001To022AndUnreleasedRule022AndVersion4_16Rules011To019
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedReciprocalFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReciprocalSubstitution
import OSR.Toolkit.SquareRootRatio

@[expose] public section

set_option linter.unusedSimpArgs false

/-! # Rubi section 1.2.3.6: the substitution y = 1/x with a factor that is constant near each point -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts_of_admits ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree]) (fun E => ?_) fun E hE => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by simp [TermIsDefined])
  have hP := hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl
  have hX := hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution, AllConditionsHold, ConditionHolds, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, exists_eq_left', Option.some.injEq, toInt_neg_one, toInt_ofNat, toInt_one_eq_some, exists_const, List.mem_singleton] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "d" = d, env "c" = c, env "n2" = n2 at *
  obtain ⟨⟨s1, h1⟩, hn2, -, e0⟩ := hc
  subst hn2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  replace e0 : (FieldInterpretation.complex.withHeadInterpretation E).ext.bindDefined ⟨"rubi1", "Expon"⟩ [⟨fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Pq" [v], fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "Pq" [v]⟩] [] := by
    have e1 := e0.2
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, exists_eq_left', Option.some.injEq, toInt_neg_one, toInt_ofNat, toInt_one_eq_some, exists_const, List.mem_singleton] at e1
    exact e1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (FieldInterpretation.complex.withHeadInterpretation E).ext.bind ⟨"rubi1", "Expon"⟩ [fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Pq" [v]] [] = (N : ℂ) := ⟨_, hX.1 _ _⟩
  simp only [hN, hdf, e0, one_mul, exists_const, true_and, and_true] at hF e0 ⊢
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_complex E (e := d) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨hv.1.1, (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have vi := inv_ne_zero v0
  have w3 := (InterpretationLaws.complexWithHeads E).alg.ne_zero _ _ w1
  have hu := hv.1.1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.complexWithHeads E) (x := v) (n := n) (q := -1 * n) hv.1.2.1.1 (by ring)
  obtain ⟨d2, f2⟩ := PowerIdentities.pow_reciprocal_neg (.complexWithHeads E) (x := v) (n := 2 * n) (q := -2 * n) hv.1.2.1.2 (by ring)
  have w5 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (v := v⁻¹) (e := (N : ℂ)) (r := v⁻¹ ^ (N : ℤ)) N vi (by push_cast; ring) rfl
  have w6 := (InterpretationLaws.complexWithHeads E).pow_eq_of_zpow_eq (v := v⁻¹) (e := -1) (r := v) (-1) vi (by push_cast; ring) (by rw [zpow_neg_one, inv_inv])
  have w7 := zpow_ne_zero (N : ℤ) vi
  have w4 : (PowerExtension.complexWithHeads E).powDefined v⁻¹ (m + N + 2) ∧ (PowerExtension.complexWithHeads E).pow v⁻¹ (m + N + 2) = (PowerExtension.complexWithHeads E).pow v⁻¹ m * (v⁻¹ ^ (N : ℤ) * v⁻¹ ^ 2) :=
    (InterpretationLaws.complexWithHeads E).shift (u := v⁻¹) 1 (N + 2) w1 rfl (by push_cast; ring) (by rw [zpow_one, zpow_add₀ vi, zpow_ofNat])
  rw [w2]
  simp only [w4, w5, w6, f0, f2, inv_inv, hdf, e0]
  have hY := hv.1.2.2
  generalize (PowerExtension.complexWithHeads E).pow v⁻¹ m = Y at w3 ⊢
  generalize v⁻¹ ^ (N : ℤ) = Z at w7 ⊢
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hu, hY, d0, d2, v0, vi, w1, w3, w6, w7, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, or_self, and_self, or_true, true_or]
  · field_simp

theorem rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected.heads rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E hE => ?_⟩
  have hP := hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected.heads]) _ rfl
  have hX := hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected.heads]) _ rfl
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution, rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionCorrected, AllConditionsHold, ConditionHolds, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, exists_eq_left', Option.some.injEq, toInt_neg_one, toInt_ofNat, toInt_one_eq_some, exists_const, List.mem_singleton, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "d" = d, env "c" = c, env "n2" = n2 at *
  obtain ⟨hn2, ⟨s1, h1⟩, -, e0⟩ := hc
  subst hn2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  replace e0 : (FieldInterpretation.real.withHeadInterpretation E).ext.bindDefined ⟨"rubi1", "Expon"⟩ [⟨fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "Pq" [v], fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "Pq" [v]⟩] [] := by
    have e1 := e0.2
    simp only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, exists_eq_left', Option.some.injEq, toInt_neg_one, toInt_ofNat, toInt_one_eq_some, exists_const, List.mem_singleton] at e1
    exact e1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (FieldInterpretation.real.withHeadInterpretation E).ext.bind ⟨"rubi1", "Expon"⟩ [fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "Pq" [v]] [] = (N : ℝ) := ⟨_, hX.1 _ _⟩
  simp only [hN, hdf, e0, one_mul, exists_const, true_and, and_true] at hF e0 ⊢
  obtain ⟨ω, hω⟩ := exists_eventually_scaled_pow_eq_const_mul_reciprocal_real E (e := d) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => hv.1)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have vi := inv_ne_zero v0
  have w3 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ w1
  have hu := hv.1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_reciprocal_neg (.realWithHeads E) (x := v) (n := n) (q := -1 * n) hv.2.1.1 (by ring)
  obtain ⟨d2, f2⟩ := PowerIdentities.pow_reciprocal_neg (.realWithHeads E) (x := v) (n := 2 * n) (q := -2 * n) hv.2.1.2 (by ring)
  have w5 := (InterpretationLaws.realWithHeads E).pow_eq_of_zpow_eq (v := v⁻¹) (e := (N : ℝ)) (r := v⁻¹ ^ (N : ℤ)) N vi (by push_cast; ring) rfl
  have w6 := (InterpretationLaws.realWithHeads E).pow_eq_of_zpow_eq (v := v⁻¹) (e := -1) (r := v) (-1) vi (by push_cast; ring) (by rw [zpow_neg_one, inv_inv])
  have w7 := zpow_ne_zero (N : ℤ) vi
  have w4 : (PowerExtension.realWithHeads E).powDefined v⁻¹ (N + 2) ∧ (PowerExtension.realWithHeads E).pow v⁻¹ (N + 2) = v⁻¹ ^ (N : ℤ) * v⁻¹ ^ 2 :=
    (InterpretationLaws.realWithHeads E).pow_eq_of_zpow_eq (N + 2) vi (by push_cast; ring) (by rw [zpow_add₀ vi, zpow_ofNat])
  rw [w2]
  simp only [w4, w5, w6, f0, f2, inv_inv, hdf, e0]
  have hY := hv.2.2
  generalize (PowerExtension.realWithHeads E).pow |v⁻¹| m = Y at w3 ⊢
  generalize v⁻¹ ^ (N : ℤ) = Z at w7 ⊢
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hu, hY, d0, d2, v0, vi, w1, w3, w6, w7, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, or_self, and_self, or_true, true_or]
  · field_simp

end OSR.Rubi
