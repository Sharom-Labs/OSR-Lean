module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules027To028
public import OSR.Toolkit.InverseTangentSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.VariesQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: a function of an inverse tangent and a power of a quadratic -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type}

theorem rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution_holds_of_laws [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (C : CosineOfArctanLaws I)
    (A : TrigAndExpLaws I) : SubstitutionHoldsForAllExponents I P "x" rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.conditions rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.body rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.result
      rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.integrals rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.substs := by
  refine L.substitutionHolds_of_hasStrictDerivAt_ne_zero fun env hc => ⟨P.pow (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") * (env "b")⁻¹,
    fun x => I.arctan (env "a" + env "b" * x), fun v => ?_, fun x hF => ?_⟩
  · simp [exprValue]
  replace hF := hF.self_of_nhds
  simp only [rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨k, hk⟩, hb, hv, e1, e2, e3⟩ := hc
  have hl : I.arctanDefined (env "a" + env "b" * x) := by tauto
  obtain ⟨s1, s2⟩ := C.sec_arctan_sq A hl
  have h4 : (4 : 𝕜) * env "v2" ≠ 0 := mul_ne_zero (by norm_num) hv
  have key : env "v0" + env "v1" * x + env "v2" * x ^ 2 = (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) *
      (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ h4]
    linear_combination e1 + x * e2 + x ^ 2 * e3
  have hp : P.powDefined (env "v0" + env "v1" * x + env "v2" * x ^ 2) (env "n") := by tauto
  have q0 := L.pow.ne_zero _ _ hp
  rw [key] at q0
  have w0 := right_ne_zero_of_mul q0
  have k0 := left_ne_zero_of_mul q0
  have p1 : P.powDefined (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") := by
    rw [hk]
    exact L.pow.int_defined _ _ k0
  have s3 : I.fn .sec (I.arctan (env "a" + env "b" * x)) ≠ 0 := fun h => w0 (by rw [← s2, h]; simp)
  have p2 : P.powDefined (I.fn .sec (I.arctan (env "a" + env "b" * x))) (2 * (env "n" + 1)) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl]
    exact L.pow.int_defined _ _ s3
  have p3 : P.pow (I.fn .sec (I.arctan (env "a" + env "b" * x))) (2 * (env "n" + 1)) = (1 + (env "a" + env "b" * x) ^ 2) ^ k * (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int,
      zpow_mul, zpow_ofNat, s2, zpow_add_one₀ w0]
  refine ⟨(1 + (env "a" + env "b" * x) ^ 2)⁻¹ * env "b", by tauto, ?_, ?_, ?_, ?_, ?_⟩
  · -- the derivative
    exact (C.hasStrictDerivAt_arctan hl).comp x (hasStrictDerivAt_affine _ _ x)
  · exact mul_ne_zero (inv_ne_zero w0) hb
  · tauto
  · rw [p3, key, hk, L.pow.pow_int, L.pow.pow_int, mul_zpow]
    generalize (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) ^ k = X, (1 + (env "a" + env "b" * x) ^ 2) = V at *
    field_simp
  · tauto

theorem rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution_holds_of_laws [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (C : CosineOfArctanLaws I)
    (A : TrigAndExpLaws I) : SubstitutionHoldsForAllExponents I P "x" rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.conditions rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.body rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.result
      rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.integrals rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.substs := by
  refine L.substitutionHolds_of_hasStrictDerivAt_ne_zero fun env hc => ⟨-1 * P.pow (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") * (env "b")⁻¹,
    fun x => I.arctan (env "a" + env "b" * x)⁻¹, fun v => ?_, fun x hF => ?_⟩
  · simp [exprValue]
  replace hF := hF.self_of_nhds
  simp only [rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution, L.pow.pow_neg_one, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨k, hk⟩, hb, hv, e1, e2, e3⟩ := hc
  have hl : I.arctanDefined (env "a" + env "b" * x)⁻¹ := by tauto
  have w1 : env "a" + env "b" * x ≠ 0 := L.ne_zero_of_pow_neg_one_defined hF.1.1.1
  obtain ⟨s1, s2⟩ := C.csc_arctan_inv_sq A hl w1
  have h4 : (4 : 𝕜) * env "v2" ≠ 0 := mul_ne_zero (by norm_num) hv
  have key : env "v0" + env "v1" * x + env "v2" * x ^ 2 = (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) *
      (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ h4]
    linear_combination e1 + x * e2 + x ^ 2 * e3
  have hp : P.powDefined (env "v0" + env "v1" * x + env "v2" * x ^ 2) (env "n") := by tauto
  have q0 := L.pow.ne_zero _ _ hp
  rw [key] at q0
  have w0 := right_ne_zero_of_mul q0
  have k0 := left_ne_zero_of_mul q0
  have p1 : P.powDefined (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") := by
    rw [hk]
    exact L.pow.int_defined _ _ k0
  have s3 : I.fn .csc (I.arctan (env "a" + env "b" * x)⁻¹) ≠ 0 := fun h => w0 (by rw [← s2, h]; simp)
  have p2 : P.powDefined (I.fn .csc (I.arctan (env "a" + env "b" * x)⁻¹)) (2 * (env "n" + 1)) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl]
    exact L.pow.int_defined _ _ s3
  have p3 : P.pow (I.fn .csc (I.arctan (env "a" + env "b" * x)⁻¹)) (2 * (env "n" + 1)) = (1 + (env "a" + env "b" * x) ^ 2) ^ k * (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int,
      zpow_mul, zpow_ofNat, s2, zpow_add_one₀ w0]
  refine ⟨-((1 + (env "a" + env "b" * x) ^ 2)⁻¹ * env "b"), by tauto, ?_, ?_, ?_, ?_, ?_⟩
  · -- the derivative
    refine ((C.hasStrictDerivAt_arctan hl).comp x (hasStrictDerivAt_affine_inv w1)).congr_deriv ?_
    have w2 : 1 + (env "a" + env "b" * x)⁻¹ ^ 2 ≠ 0 := C.ne _ hl
    generalize env "a" + env "b" * x = w at *
    have w3 : w ^ 2 + 1 ≠ 0 := fun h => w2 (by field_simp; linear_combination h)
    have w4 : 1 + w ^ 2 ≠ 0 := fun h => w3 (by linear_combination h)
    field_simp
    ring
  · exact neg_ne_zero.2 (mul_ne_zero (inv_ne_zero w0) hb)
  · tauto
  · rw [p3, key, hk, L.pow.pow_int, L.pow.pow_int, mul_zpow]
    generalize (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) ^ k = X, (1 + (env "a" + env "b" * x) ^ 2) = V at *
    field_simp
  · tauto

theorem rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.heads rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.heads], fun E _ =>
    rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) (.realWithHeads E)⟩

theorem rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.heads rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.heads], fun E _ =>
    rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) (.realWithHeads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.heads rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.heads]) (fun E _ => by
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution])
    refine ⟨.of_forall fun v => by simp [rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution, DefinedWithPowers, evalWithPowers], (hasNonzeroDerivativeNear_one_add_sq
      (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a"))
        (.of_forall fun v => by fun_prop)).congr fun v => ?_⟩
    simp [rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution, evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two])
    fun E _ => rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E)

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.heads rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.heads]) (fun E _ => by
    have K := (InterpretationLaws.complexWithHeads E).pow
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t ht e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution])
    have h0 : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ≠ 0 := ht.mono fun v hv => by
      simp only [rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hv
      exact (InterpretationLaws.complexWithHeads E).ne_zero_of_pow_neg_one_defined hv.1.1.1
    have h2 : HasNonzeroDerivativeNear t fun v => (1 + 0 * v) * (env "a" + env "b" * v)⁻¹ :=
      HasNonzeroDerivativeNear.mul_inv_linear (by simpa using hb) h0
    refine ⟨h0.mono fun v hv => by simp [rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution, DefinedWithPowers, evalWithPowers, hv], (hasNonzeroDerivativeNear_one_add_sq h2
      (h0.mono fun v hv => by fun_prop (disch := assumption))).congr fun v => ?_⟩
    simp [rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution, evalWithPowers, K.pow_two, K.pow_neg_one])
    fun E _ => rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
