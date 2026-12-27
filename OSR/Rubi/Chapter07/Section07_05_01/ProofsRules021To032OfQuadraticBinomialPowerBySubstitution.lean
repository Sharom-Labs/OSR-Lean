module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReciprocalRoots
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: substitution by `1/x` with a root of `d + e x²` -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `e + d/x²` has a root where `d + e x²` has one. -/
theorem Section07_05_01.squareRootDefinedAndNonzero_reciprocal_quadratic_real {E : HeadInterpretation ℝ} {d e x : ℝ} (x0 : x ≠ 0) (h : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (d + e * x ^ 2)) :
    SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (e + d * (x ^ 2)⁻¹) := by
  rw [squareRootDefinedAndNonzero_real_iff_pos] at h ⊢
  have h1 : 0 < x ^ 2 := by positivity
  have h2 : d + e * x ^ 2 = (e + d * (x ^ 2)⁻¹) * x ^ 2 := by field_simp; ring
  exact (mul_pos_iff_of_pos_right h1).1 (h2 ▸ h)

/-- The cut is a curve for `d ≠ 0`, where `1/(c x)` has a value. -/
theorem Section07_05_01.branchCutsAreThin_add_div_sq {E : HeadInterpretation ℂ} {F : Expr} {cs : List Condition}
    (hF : containsSubterm (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true)
    (hd : Condition.ne (.var "d") (.int 0) ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F
      [.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "d" ≠ 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using hc _ hd
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := ht.mono fun v hv => by
    have h : (¬env "c" = 0 ∧ ¬v = 0) ∨ (PowerExtension.complexWithHeads E).powDefined (env "c" * v) (-1) := by
      simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_of_containsSubterm F hF).1 hv)
    exact h.elim (fun h => h.2) fun h => right_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h)
  refine ⟨h0.mono fun v hv => by simp [DefinedWithPowers, evalWithPowers, hv, (InterpretationLaws.complexWithHeads E).pow.pow_two], ?_⟩
  refine ⟨fun v => env "d" * (-(2 * v) / (v ^ 2) ^ 2), (h0.filter_mono nhdsWithin_le_nhds).mono fun v hv => ⟨?_, ?_⟩⟩
  · refine ((((hasDerivAt_pow 2 v).fun_inv (pow_ne_zero 2 hv)).const_mul (env "d")).const_add (env "e")).congr_deriv
      (by simp) |>.congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one]
  · exact mul_ne_zero d0 (div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hv)) (pow_ne_zero 2 (pow_ne_zero 2 hv)))

theorem rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (_ : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.body ∧ (env "x" ≠ 0 →
      SquareRootDefinedAndNonzero I (env "d" + env "e" * env "x" ^ 2) → SquareRootDefinedAndNonzero I (env "e" + env "d" * (env "x" ^ 2)⁻¹)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.body) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.conditions F rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.result rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.integrals rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (env "d" + env "e" * v ^ 2) 2 * (v * I.root (env "e" + env "d" * (v ^ 2)⁻¹) 2)⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).2
  replace ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).1
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution] at ht ⊢
  read_rule at ht hS ⊢
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  have rE : SquareRootDefinedAndNonzero I (env "e" + env "d" * (t ^ 2)⁻¹) := hS t0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 1))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q4 : ¬t * I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 r0
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.hasDerivAt_root_div_mul_reciprocal_root_eq_zero t0 rU rE, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads], fun E _ => rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
    (fun _ h => ⟨h, fun h0 h1 => Section07_05_01.squareRootDefinedAndNonzero_reciprocal_quadratic_real h0 h1⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(e + d/x²)`. -/
theorem rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_add_div_sq (by decide) (by simp [rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution]),
    rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (_ : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.body ∧ (env "x" ≠ 0 →
      SquareRootDefinedAndNonzero I (env "d" + env "e" * env "x" ^ 2) → SquareRootDefinedAndNonzero I (env "e" + env "d" * (env "x" ^ 2)⁻¹)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.body) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.conditions F rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.result rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.integrals rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (env "d" + env "e" * v ^ 2) 2 * (v * I.root (env "e" + env "d" * (v ^ 2)⁻¹) 2)⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).2
  replace ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).1
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution] at ht ⊢
  read_rule at ht hS ⊢
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  have rE : SquareRootDefinedAndNonzero I (env "e" + env "d" * (t ^ 2)⁻¹) := hS t0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 1))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q4 : ¬t * I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 r0
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.hasDerivAt_root_div_mul_reciprocal_root_eq_zero t0 rU rE, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads], fun E _ => rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
    (fun _ h => ⟨h, fun h0 h1 => Section07_05_01.squareRootDefinedAndNonzero_reciprocal_quadratic_real h0 h1⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(e + d/x²)`. -/
theorem rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_add_div_sq (by decide) (by simp [rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution]),
    rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (R : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.body ∧ (env "x" ≠ 0 →
      SquareRootDefinedAndNonzero I (env "d" + env "e" * env "x" ^ 2) → SquareRootDefinedAndNonzero I (env "e" + env "d" * (env "x" ^ 2)⁻¹)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.body) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.conditions F rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.result rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.integrals rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (env "d" + env "e" * v ^ 2) 2 * (v * I.root (env "e" + env "d" * (v ^ 2)⁻¹) 2)⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).2
  replace ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).1
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution] at ht ⊢
  read_rule at ht hS ⊢
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  have rE : SquareRootDefinedAndNonzero I (env "e" + env "d" * (t ^ 2)⁻¹) := hS t0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 1) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 1) t0
  obtain ⟨d2, e2⟩ := L.pow_neg_eq_inv_pow d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q4 : ¬t * I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 r0
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.hasDerivAt_root_div_mul_reciprocal_root_eq_zero t0 rU rE, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads], fun E _ => rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
    (fun _ h => ⟨h, fun h0 h1 => Section07_05_01.squareRootDefinedAndNonzero_reciprocal_quadratic_real h0 h1⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(e + d/x²)`. -/
theorem rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_add_div_sq (by decide) (by simp [rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution]),
    rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

theorem rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (R : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.body ∧ (env "x" ≠ 0 →
      SquareRootDefinedAndNonzero I (env "d" + env "e" * env "x" ^ 2) → SquareRootDefinedAndNonzero I (env "e" + env "d" * (env "x" ^ 2)⁻¹)))
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.body) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.conditions F rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.result rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.integrals rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (env "d" + env "e" * v ^ 2) 2 * (v * I.root (env "e" + env "d" * (v ^ 2)⁻¹) 2)⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).2
  replace ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).1
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution] at ht ⊢
  read_rule at ht hS ⊢
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  have rE : SquareRootDefinedAndNonzero I (env "e" + env "d" * (t ^ 2)⁻¹) := hS t0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 1) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 1) t0
  obtain ⟨d2, e2⟩ := L.pow_neg_eq_inv_pow d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q4 : ¬t * I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = 0 := mul_ne_zero t0 r0
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.hasDerivAt_root_div_mul_reciprocal_root_eq_zero t0 rU rE, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads], fun E _ => rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
    (fun _ h => ⟨h, fun h0 h1 => Section07_05_01.squareRootDefinedAndNonzero_reciprocal_quadratic_real h0 h1⟩) fun _ => rfl⟩

/-- Off the branch cut of `√(e + d/x²)`. -/
theorem rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution.heads], fun E _ => ⟨Section07_05_01.branchCutsAreThin_add_div_sq (by decide) (by simp [rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution]),
    rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).imp id fun h _ _ => squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by
        simpa [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _⟩⟩

end

end OSR.Rubi
