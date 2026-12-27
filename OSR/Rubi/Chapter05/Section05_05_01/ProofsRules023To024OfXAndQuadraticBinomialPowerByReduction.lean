module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules001To036
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_05_01.ProofsRules025To026AndUnreleasedRules033To034OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SlitRoots
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: integration by parts of `x (d + e x²)^p arcsec(c x)` -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem Section05_05_01.branchCutsAreThin_sq_under_conditions {E : HeadInterpretation ℂ} {F : Expr} {cs : List Condition}
    (hF : containsSubterm (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F
      [.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))] :=
  fun env _ => branchCutsAreThin_sq hF env (by simp)

theorem rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.body) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.conditions F rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.result rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have ht := hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction] at hc hF ht ⊢
  read_rule at hc hF ht hS ⊢
  obtain ⟨p1, e0⟩ := hc
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arccos_reciprocal_near hu c0 u0 (hF.mono fun v hv => by tauto)
  have k0 : SquareRootDefinedAndNonzero I (env "c" ^ 2 * t ^ 2) := hS u0
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ ((ic.arccos_iff _).1 hf), ic.radicand_ne_zero_of_root_ne_zero (ic.arcsin_root _ ((ic.arccos_iff _).1 hf)) s0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : env "c" ^ 2 * t ^ 2 + -1 * 1 = env "c" ^ 2 * t ^ 2 + -1 := by ring
  have sS : HasLogarithmicDerivativeAt (fun v => env "c" ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨k0.2, ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).congr_deriv (by simp; field_simp)⟩
  have hφ : HasDerivAt (fun v => -1 * env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (env "c" ^ 2 * v ^ 2) 2)⁻¹)) 0 t :=
    ((((hasLogarithmicDerivativeAt_id t0).mul (sS.root L k0.1).inv).hasDerivAt_zero (by field_simp; ring)).const_mul _).congr_deriv (mul_zero _)
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (2 * env "e" * (env "p" + 1))⁻¹
  have q0 := R.ne _ k0
  have q1 := R.ne _ k1
  have q2 := R.sq _ k0
  have q3 := k0.1
  have q4 := k2.1
  have q5 : ¬(t * (I.root (env "c" ^ 2 * t ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) 2)) = 0 := mul_ne_zero t0 (mul_ne_zero q0 q1)
  have q6 : ¬(2 * env "e" * (env "p" + 1)) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) p1
  have q7 : ¬(2 * env "e" * (env "p" + 1) * I.root (env "c" ^ 2 * t ^ 2) 2) = 0 := mul_ne_zero q6 q0
  rw [z1, add_assoc, add_neg_cancel, add_zero] at hA
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * (env "a" + env "b" * I.fn .arccos (env "c" * v)⁻¹) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => -1 * env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (env "c" ^ 2 * v ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · simp only [mul_inv]
    ring
  rotate_right
  · clear hA hφ sS hW hu
    beta_reduce
    rw [e1]
    generalize I.root (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.root (env "c" ^ 2 * t ^ 2) 2 = q at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize I.fn .arccos (env "c" * t)⁻¹ = Y
    generalize (env "d" + env "e" * t ^ 2) = Z
    have q8 : (env "c" * t) ^ 2 = q ^ 2 := by rw [q2]; ring
    rw [q8]
    have p2 : env "p" + 1 ≠ 0 := p1
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.heads rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.heads], fun E _ => rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (.real E) (fun _ h => ⟨h, fun h => squareRootDefinedAndNonzero_real_iff_pos.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.heads rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.heads], fun E _ => ⟨Section05_05_01.branchCutsAreThin_sq_under_conditions (by decide),
    rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.body ∧
      (env "c" * env "x" ≠ 0 → SquareRootDefinedAndNonzero I (env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.body) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.conditions F rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.result rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have ht := hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction] at hc hF ht ⊢
  read_rule at hc hF ht hS ⊢
  obtain ⟨p1, e0⟩ := hc
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu c0 u0 (hF.mono fun v hv => by tauto)
  have k0 : SquareRootDefinedAndNonzero I (env "c" ^ 2 * t ^ 2) := hS u0
  have z1 : 1 - (env "c" * t)⁻¹ ^ 2 = 1 + -(env "c" ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow, sub_eq_add_neg]
  have k1 : SquareRootDefinedAndNonzero I (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) :=
    z1 ▸ ⟨ic.arcsin_root _ hf, ic.radicand_ne_zero_of_root_ne_zero (ic.arcsin_root _ hf) s0⟩
  obtain ⟨k2, k3⟩ := R.root_sub_one_eq_root_mul_root_one_sub_inv k0 k1
  have v0 : env "c" ^ 2 * t ^ 2 + -1 * 1 = env "c" ^ 2 * t ^ 2 + -1 := by ring
  have sS : HasLogarithmicDerivativeAt (fun v => env "c" ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨k0.2, ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).congr_deriv (by simp; field_simp)⟩
  have hφ : HasDerivAt (fun v => env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (env "c" ^ 2 * v ^ 2) 2)⁻¹)) 0 t :=
    ((((hasLogarithmicDerivativeAt_id t0).mul (sS.root L k0.1).inv).hasDerivAt_zero (by field_simp; ring)).const_mul _).congr_deriv (mul_zero _)
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.hasDerivAt_pow_comp dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (2 * env "e" * (env "p" + 1))⁻¹
  have q0 := R.ne _ k0
  have q1 := R.ne _ k1
  have q2 := R.sq _ k0
  have q3 := k0.1
  have q4 := k2.1
  have q5 : ¬(t * (I.root (env "c" ^ 2 * t ^ 2) 2 * I.root (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) 2)) = 0 := mul_ne_zero t0 (mul_ne_zero q0 q1)
  have q6 : ¬(2 * env "e" * (env "p" + 1)) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) p1
  have q7 : ¬(2 * env "e" * (env "p" + 1) * I.root (env "c" ^ 2 * t ^ 2) 2) = 0 := mul_ne_zero q6 q0
  rw [z1, add_assoc, add_neg_cancel, add_zero] at hA
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * (env "a" + env "b" * I.fn .arcsin (env "c" * v)⁻¹) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (env "c" ^ 2 * v ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · simp only [mul_inv]
    ring
  rotate_right
  · clear hA hφ sS hW hu
    beta_reduce
    rw [e1]
    generalize I.root (1 + -(env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.root (env "c" ^ 2 * t ^ 2) 2 = q at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize I.fn .arcsin (env "c" * t)⁻¹ = Y
    generalize (env "d" + env "e" * t ^ 2) = Z
    have q8 : (env "c" * t) ^ 2 = q ^ 2 := by rw [q2]; ring
    rw [q8]
    have p2 : env "p" + 1 ≠ 0 := p1
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.heads rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.heads], fun E _ => rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
    (.real E) (fun _ h => ⟨h, fun h => squareRootDefinedAndNonzero_real_iff_pos.2 (by rw [← mul_pow]; positivity)⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(c² x²)`. -/
theorem rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.heads rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.heads], fun E _ => ⟨Section05_05_01.branchCutsAreThin_sq_under_conditions (by decide),
    rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (.complex E)
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

end

end OSR.Rubi
