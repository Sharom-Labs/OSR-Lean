module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules020To021
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmRatios
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A polynomial of degree 2 at the inverse of `y = (a + b x)/(c + d x)`. -/
theorem Section03_02_02.quadratic_in_linear_ratio_eq {𝕜 : Type} [Field 𝕜] {a b c d v : 𝕜} (f g h : 𝕜) (hv : c + d * v ≠ 0) :
    b ^ 2 * f + -(a * b * g) + a ^ 2 * h +
        (-(2 * a * c * h) + (a * d * g + (b * c * g + -(2 * b * d * f)))) * ((a + b * v) * (c + d * v)⁻¹) +
      (d ^ 2 * f + -(c * d * g) + c ^ 2 * h) * ((a + b * v) * (c + d * v)⁻¹) ^ 2 =
        (b * c + -(a * d)) ^ 2 * (f + g * v + h * v ^ 2) * ((c + d * v)⁻¹) ^ 2 := by
  field_simp
  ring

/-- Rubi 4.17.3.0, 3.2.2 #18, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
      rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c h)
  simp only [rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc
  simp only [rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp only [ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne, true_and, and_true, Function.update_idem] at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, h0, ⟨k, hm⟩⟩ := hc
  rw [Int.cast_ofNat] at h2
  have hf := (hP _ _).1 h1
  have hp := fun x => eval_eq_coefficients_of_natDegree_lt_three hC hf ((natDegree_eq_of_exponent_head_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hp d0 d1 d2
  simp only [s1, Int.cast_zero, Int.cast_one, Int.cast_ofNat, d0, d1, d2, true_and, and_true]
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [2] = c2 at *
  simp at h0
  simp only [hp]
  simp
  have i2 : 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) := by push_cast; rfl
  simp only [hm, i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v _ h1 hv hy hl hp => ?_⟩
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, hasStrictDerivAt_linear_div_linear _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp [hE]
  · rw [sub_mul_linear_ratio_eq_div hv, Section03_02_02.quadratic_in_linear_ratio_eq _ _ _ hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (K.ne_zero _ _ h1))
      (pow_ne_zero 2 (inv_ne_zero hv))), ⟨hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [sub_mul_linear_ratio_eq_div hv, Section03_02_02.quadratic_in_linear_ratio_eq _ _ _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    have e1 (z : 𝕜) : (z ^ 2) ^ k = z ^ (2 * k) := by rw [← zpow_ofNat, ← zpow_mul]
    simp only [mul_add, mul_zpow, inv_zpow, inv_pow, e1, zpow_add₀ h0, zpow_add₀ hv, mul_one, zpow_ofNat]
    field_simp
    rw [mul_zpow, e1]
    ring

theorem rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponentsWithHeads rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads]) _ rfl)⟩

theorem rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponentsWithHeads rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads]) _ rfl)⟩

/-- Rubi 4.17.3.0, 3.2.2 #19, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.x rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.conditions rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.body rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.result rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.integrals
      rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c h)
  simp only [rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc
  simp only [rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp only [ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne, true_and, and_true, Function.update_idem] at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, hs, ⟨j, hn⟩, h0, ⟨k, hm⟩⟩ := hc
  rw [Int.cast_ofNat] at h2
  have hf := (hP _ _).1 h1
  have hp := fun x => eval_eq_coefficients_of_natDegree_lt_three hC hf ((natDegree_eq_of_exponent_head_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hp d0 d1 d2
  simp only [s1, Int.cast_zero, Int.cast_one, Int.cast_ofNat, d0, d1, d2, true_and, and_true]
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2x" [v]] [2] = c2 at *
  simp at h0 hs
  simp only [hp]
  simp
  have i2 : 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) := by push_cast; rfl
  simp only [mul_pow_mul_pow_eq_ratio_pow_int K hn hs, hm, i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v _ h1 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy : P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "n") :=
    hn ▸ K.int_defined _ _ (mul_ne_zero hu (inv_ne_zero hv))
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, hasStrictDerivAt_linear_div_linear _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp [hE]
  · rw [sub_mul_linear_ratio_eq_div hv, Section03_02_02.quadratic_in_linear_ratio_eq _ _ _ hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (K.ne_zero _ _ h1))
      (pow_ne_zero 2 (inv_ne_zero hv))), ⟨hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [sub_mul_linear_ratio_eq_div hv, Section03_02_02.quadratic_in_linear_ratio_eq _ _ _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    have e1 (z : 𝕜) : (z ^ 2) ^ k = z ^ (2 * k) := by rw [← zpow_ofNat, ← zpow_mul]
    simp only [mul_add, mul_zpow, inv_zpow, inv_pow, e1, zpow_add₀ h0, zpow_add₀ hv, mul_one, zpow_ofNat]
    field_simp
    rw [mul_zpow, e1]
    ring

theorem rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real : rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponentsWithHeads rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex : rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponentsWithHeads rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
