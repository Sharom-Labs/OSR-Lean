module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.RealRule
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Fourth-root substitutions using the original square coordinate -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def fourthRootSquareCoordinate : Expr :=
  .app2 .root (.app2 .mul (.app2 .add (.pow (.var "x") (.int 4))
    (.app2 .mul (.int (-1)) (.var "a"))) (.pow (.var "b") (.int (-1)))) (.int 2)

def fourthRootSquareCoordinateFactor : Expr :=
  .app2 .mul (.app2 .mul (.int 2) (.app1 .abs (.var "x")))
    (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))

def rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate : CalculusRule :=
  { rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution with
    id := "integration.rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:28"
    result := .app2 .mul fourthRootSquareCoordinateFactor (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.var "x") (.int 2)) (.pow fourthRootSquareCoordinate (.int (-1))))]
    excluded := [.var "x"]
    conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate.heads : List HeadSemantics := []

private theorem rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate_real_plain :
    rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate.HoldsForIntegrandWithPowers .real .real
      (undefinedAtZerosOf rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate.body [.var "x"]) := by
  refine substitutionHoldsForAllExponents_of_sign_factor (by decide) fun env hc => ?_
  have hb : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "b") (hc _ List.mem_cons_self)
  refine ⟨2 / env "b", fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℝ), fun v hF => ?_⟩
  have h := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hF.self_of_nhds
  have hv : v ≠ 0 := (h.2 _ List.mem_cons_self).2
  dsimp only [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution, fourthRootSquareCoordinate, fourthRootSquareCoordinateFactor] at h ⊢
  simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
    RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff,
    RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff,
    RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
    RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_pow_iff,
    evalWithPowers, evalWithPowers_excludedExpressionsNonzero, RealRule.small_int_casts_real,
    RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values,
    Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true] at h ⊢
  have hU := h.1.1
  let U := env "a" + env "b" * v ^ 2
  let y := U ^ (4⁻¹ : ℝ)
  have h4 : y ^ (4 : ℕ) = U := by
    change (U ^ (4⁻¹ : ℝ)) ^ (4 : ℕ) = U
    rw [← Real.rpow_natCast]
    exact RealRule.rpow_quarter hU
  have hY := (Real.rpow_pos_of_pos hU (4⁻¹ : ℝ)).ne'
  have hr : (y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹ = v ^ 2 := by
    have h4r : y ^ (4 : ℝ) = U := (Real.rpow_natCast y 4).trans h4
    rw [h4r]
    dsimp [U]
    field_simp
    ring
  have hd := RealRule.hasStrictDerivAt_rpow_quarter
    (((hasStrictDerivAt_pow 2 v).const_mul (env "b")).const_add (env "a")) hU
  refine ⟨hv, hU, ?_, ?_, _, hd, ?_, ?_⟩
  · intro E hE hx
    rw [hx, hE "b" (by decide) (by decide)]
    refine ⟨⟨⟨trivial, trivial⟩, mul_ne_zero hb hv⟩, ?_⟩
    change 2 * |v| * (env "b" * v)⁻¹ = _
    rw [mul_inv, div_eq_mul_inv]
    ring
  · change (env "b" ≠ 0 ∧ 0 ≤ (y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹) ∧
        √((y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹) ≠ 0
    erw [hr, Real.sqrt_sq_eq_abs]
    exact ⟨⟨hb, sq_nonneg _⟩, abs_ne_zero.mpr hv⟩
  · simp [hb, hv, hY, hU.ne']
  · change (U ^ (4⁻¹ : ℝ))⁻¹ = 2 / env "b" * (|v| * v⁻¹) *
      (y ^ 2 * (√((y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹))⁻¹ *
        (env "b" * (2 * v ^ (2 - 1)) * (y * (4 * U)⁻¹)))
    change (y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹ = v ^ 2 at hr
    erw [hr, Real.sqrt_sq_eq_abs]
    change (y)⁻¹ = _
    rw [← h4]
    field_simp [abs_ne_zero.mpr hv, show y ≠ 0 from hY]
    ring

theorem rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate_holds_real :
    rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate.heads], fun E _ => ?_⟩
  refine ⟨?_, ?_⟩
  · intro env hc t hF e he
    obtain rfl := List.mem_singleton.1 he
    exact (eventually_ne_zero_of_hasDerivAt (hasDerivAt_id t) (fun _ => one_ne_zero)).mono
      fun v hv => ⟨trivial, hv⟩
  have h := rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate_real_plain
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution,
    SubstitutionHoldsForAllExponents, definedWithPowers_excludedExpressionsNonzero,
    evalWithPowers_excludedExpressionsNonzero, List.mem_singleton, forall_eq,
    List.lookup, beq_self_eq_true, ite_true, Option.some.injEq, forall_eq',
    substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
    fourthRootSquareCoordinateFactor, fourthRootSquareCoordinate, List.map] at h ⊢
  read_rule at h ⊢
  exact h

def rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate : CalculusRule :=
  { rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution with
    id := "integration.rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:32"
    result := .app2 .mul fourthRootSquareCoordinateFactor (.var "I1")
    integrals := [("I1", (.pow fourthRootSquareCoordinate (.int (-1))))]
    excluded := [.var "x"]
    conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate.heads : List HeadSemantics := []

private theorem rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate_real_plain :
    rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate.HoldsForIntegrandWithPowers .real .real
      (undefinedAtZerosOf rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate.body [.var "x"]) := by
  refine substitutionHoldsForAllExponents_of_sign_factor (by decide) fun env hc => ?_
  have hb : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "b") (hc _ List.mem_cons_self)
  refine ⟨2 / env "b", fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℝ), fun v hF => ?_⟩
  have h := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hF.self_of_nhds
  have hv : v ≠ 0 := (h.2 _ List.mem_cons_self).2
  dsimp only [rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution, fourthRootSquareCoordinate, fourthRootSquareCoordinateFactor] at h ⊢
  simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
    RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff,
    RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff,
    RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
    RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_pow_iff,
    evalWithPowers, evalWithPowers_excludedExpressionsNonzero, RealRule.small_int_casts_real,
    RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values,
    Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true] at h ⊢
  have hU := h.1.1
  let U := env "a" + env "b" * v ^ 2
  let y := U ^ (4⁻¹ : ℝ)
  have h4 : y ^ (4 : ℕ) = U := by
    change (U ^ (4⁻¹ : ℝ)) ^ (4 : ℕ) = U
    rw [← Real.rpow_natCast]
    exact RealRule.rpow_quarter hU
  have hY := (Real.rpow_pos_of_pos hU (4⁻¹ : ℝ)).ne'
  have hr : (y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹ = v ^ 2 := by
    have h4r : y ^ (4 : ℝ) = U := (Real.rpow_natCast y 4).trans h4
    rw [h4r]
    dsimp [U]
    field_simp
    ring
  have hd := RealRule.hasStrictDerivAt_rpow_quarter
    (((hasStrictDerivAt_pow 2 v).const_mul (env "b")).const_add (env "a")) hU
  refine ⟨hv, hU, ?_, ?_, _, hd, ?_, ?_⟩
  · intro E hE hx
    rw [hx, hE "b" (by decide) (by decide)]
    refine ⟨⟨⟨trivial, trivial⟩, mul_ne_zero hb hv⟩, ?_⟩
    change 2 * |v| * (env "b" * v)⁻¹ = _
    rw [mul_inv, div_eq_mul_inv]
    ring
  · change (env "b" ≠ 0 ∧ 0 ≤ (y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹) ∧
        √((y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹) ≠ 0
    erw [hr, Real.sqrt_sq_eq_abs]
    exact ⟨⟨hb, sq_nonneg _⟩, abs_ne_zero.mpr hv⟩
  · simp [hb, hv, hY, hU.ne']
  · change (U ^ (3 * 4⁻¹ : ℝ))⁻¹ = 2 / env "b" * (|v| * v⁻¹) *
      ((√((y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹))⁻¹ *
        (env "b" * (2 * v ^ (2 - 1)) * (y * (4 * U)⁻¹)))
    change (y ^ (4 : ℝ) + -1 * env "a") * (env "b")⁻¹ = v ^ 2 at hr
    erw [hr, Real.sqrt_sq_eq_abs]
    rw [show (3 * 4⁻¹ : ℝ) = 4⁻¹ * (3 : ℕ) by ring, Real.rpow_mul hU.le, Real.rpow_natCast]
    change (y ^ (3 : ℕ))⁻¹ = _
    rw [← h4]
    field_simp [abs_ne_zero.mpr hv, show y ≠ 0 from hY]
    ring

theorem rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate_holds_real :
    rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate.heads], fun E _ => ?_⟩
  refine ⟨?_, ?_⟩
  · intro env hc t hF e he
    obtain rfl := List.mem_singleton.1 he
    exact (eventually_ne_zero_of_hasDerivAt (hasDerivAt_id t) (fun _ => one_ne_zero)).mono
      fun v hv => ⟨trivial, hv⟩
  have h := rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate_real_plain
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution,
    SubstitutionHoldsForAllExponents, definedWithPowers_excludedExpressionsNonzero,
    evalWithPowers_excludedExpressionsNonzero, List.mem_singleton, forall_eq,
    List.lookup, beq_self_eq_true, ite_true, Option.some.injEq, forall_eq',
    substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
    fourthRootSquareCoordinateFactor, fourthRootSquareCoordinate, List.map] at h ⊢
  read_rule at h ⊢
  exact h

example :
    let env : String → ℝ := fun k => if k = "a" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate.body ∧ env "x" ≠ 0 := by
  norm_num [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitutionBySquareCoordinate, rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real]

example :
    let env : String → ℝ := fun k => if k = "a" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate.body ∧ env "x" ≠ 0 := by
  norm_num [rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitutionBySquareCoordinate, rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
