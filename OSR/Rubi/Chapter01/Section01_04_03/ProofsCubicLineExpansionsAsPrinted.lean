module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules036To045
import OSR.FractionalPower.PrincipalValues.DoubledExponents
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_04_03.ProofsWithPrincipalValuesByRotation
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! The square root used by the older proof is not part of the formula.
In the complex interpretation it imposes no restriction on the nonzero scalar
quotient. In the real power convention the printed fractional power itself
fails for a negative quotient. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def negativeCubicSample (v : String) : ℝ :=
  if v = "b" then -1 else if v = "e" then 2 else 1

private theorem source_near_zero : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v ∧ 0 < 1 - v ^ 3 := by
  have h1 : Continuous (fun v : ℝ => 1 + v) := by fun_prop
  have h3 : Continuous (fun v : ℝ => 1 - v ^ 3) := by fun_prop
  exact (h1.continuousAt.eventually (lt_mem_nhds (by norm_num))).and
    (h3.continuousAt.eventually (lt_mem_nhds (by norm_num)))

private theorem not_integer_one_third : ¬ ∃ k : ℤ, (3 : ℝ)⁻¹ = k := by
  rintro ⟨k, hk⟩
  have h0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by rw [← hk]; norm_num)
  have h1 : (1 : ℤ) ≤ k := by omega
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  rw [← hk] at h1'
  norm_num at h1'

local macro "cubic_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, negativeCubicSample, Function.update, FieldInterpretation.real,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff,
    PowerExtension.real, intValue_real_two, intValue_real_neg_one, Real.rpow_natCast,
    Real.rpow_neg_one, Real.rpow_two, not_integer_one_third])

/-- Retain the original tests and pattern parameters, not the extra square-root test. -/
def rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted : CalculusRule := { rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients with
  id := "integration.rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:36"
  conditions := rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.conditions.dropLast }

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted_holds_complex : rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have h := rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients] at h ⊢
  refine fun env hc => h env fun c hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (solve | apply hc; simp [List.dropLast])
  have ha := hc (.ne (.var "a") (.int 0)) (by simp [List.dropLast])
  have hb := hc (.ne (.var "b") (.int 0)) (by simp [List.dropLast])
  simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex] at ha hb
  simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList,
    FieldInterpretation.complex, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
    intValue?_eq_some_iff, ha, hb, sqrt_ne_zero (mul_ne_zero hb (inv_ne_zero ha))]

/-- At `a = c = d = f = 1`, `b = -1`, `e = 2`, and `x = 0` the source is regular,
but the constant fractional power of `b/a` in the second residual has no real value. -/
theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl negativeCubicSample 0 ?_ ?_
    (r.integrals[1]!) (by simp [r, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients]) ?_
  · intro c hc
    simp only [r, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> cubic_real [negativeCubicSample]
  · filter_upwards [source_near_zero] with z ⟨h1, h3⟩
    have h3' : 0 < 1 + -z ^ 3 := by simpa only [sub_eq_add_neg] using h3
    cubic_real [r, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients, h1, h3', (Real.sqrt_pos.2 h3')]
    linarith
  · cubic_real [r, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients]
    exact fun k hk => not_integer_one_third ⟨k, by simpa only [one_div] using hk⟩

/-- Retain the original tests and pattern parameters, not the extra square-root test. -/
def rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted : CalculusRule := { rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients with
  id := "integration.rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:45"
  conditions := rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.conditions.dropLast }

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted_holds_complex : rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  have h := rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients] at h ⊢
  refine fun env hc => h env fun c hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (solve | apply hc; simp [List.dropLast])
  have ha := hc (.ne (.var "a") (.int 0)) (by simp [List.dropLast])
  have hb := hc (.ne (.var "b") (.int 0)) (by simp [List.dropLast])
  simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex] at ha hb
  simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList,
    FieldInterpretation.complex, PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_neg_one,
    intValue?_eq_some_iff, ha, hb, sqrt_ne_zero (mul_ne_zero hb (inv_ne_zero ha))]

/-- At `a = c = d = f = 1`, `b = -1`, `e = 2`, and `x = 0` the source is regular,
but the constant fractional power of `b/a` in the second residual has no real value. -/
theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl negativeCubicSample 0 ?_ ?_
    (r.integrals[1]!) (by simp [r, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients]) ?_
  · intro c hc
    simp only [r, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cubic_real [negativeCubicSample]
  · filter_upwards [source_near_zero] with z ⟨h1, h3⟩
    have h3' : 0 < 1 + -z ^ 3 := by simpa only [sub_eq_add_neg] using h3
    cubic_real [r, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients, h1, h3', (Real.sqrt_pos.2 h3')]
    linarith
  · cubic_real [r, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients]
    exact fun k hk => not_integer_one_third ⟨k, by simpa only [one_div] using hk⟩

/-- The signed real cube root `u / ((u²)^(1/3))` of the nonzero quotient `u = b/a`. -/
def signedCubicQuotientRoot : Expr :=
  let u := .app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))
  .app2 .mul u (.pow (.pow (.pow u (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))

private theorem cubic_line_divisor_ne_zero (a b c d q s : ℝ)
    (hq : a * q ^ 3 = b) (hs : s ^ 2 = 3)
    (ht : b ^ 2 * c ^ 6 - 20 * a * b * c ^ 3 * d ^ 3 - 8 * a ^ 2 * d ^ 6 ≠ 0) :
    (1 + s) * d - c * q ≠ 0 := by
  intro h
  have h' : (q * c - d) ^ 2 - 3 * d ^ 2 = 0 := by
    linear_combination -(q * c - d + d * s) * h + d ^ 2 * hs
  apply ht
  rw [← hq]
  linear_combination (norm := ring1)
    a ^ 2 * (q ^ 4 * c ^ 4 + 2 * q ^ 3 * c ^ 3 * d + 6 * q ^ 2 * c ^ 2 * d ^ 2 -
      4 * q * c * d ^ 3 + 4 * d ^ 4) * h'

private theorem real_cube_of_signed_quotient (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * (b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ ((3 : ℝ)⁻¹))⁻¹) ^ 3 = b := by
  have h : 0 < (b * a⁻¹) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hb (inv_ne_zero ha))
  have hp := InterpretationLaws.real.root_power_pow_eq_self
    (u := (b * a⁻¹) ^ 2) (p := (3 : ℝ)⁻¹) (Or.inl h) 3 (by norm_num)
  change ((((b * a⁻¹) ^ 2) ^ ((3 : ℝ)⁻¹)) ^ 3) = (b * a⁻¹) ^ 2 at hp
  rw [mul_pow, inv_pow, hp]
  field_simp

/-- Use the signed real cube root without imposing a sign on `b/a`. -/
def rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot : CalculusRule := { rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted with
  id := "integration.rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) signedCubicQuotientRoot) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) signedCubicQuotientRoot)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) signedCubicQuotientRoot)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul signedCubicQuotientRoot (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))] }

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot_holds_real : rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot.HoldsForAllExponents .real := by
  apply InterpretationLaws.real.reductionHolds_of_linear_combination (by decide)
  intro env hc x hF
  simp only [rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients, List.dropLast, signedCubicQuotientRoot,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, FieldInterpretation.real, PowerExtension.real,
    Real.rpow_natCast, Real.rpow_neg_one, Real.rpow_two, mul_one, one_mul] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨ht, _, _, ha, hb⟩ := hc
  obtain ⟨hs, hn⟩ := hF
  have hz := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  have hp : 0 < (b * a⁻¹) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hb (inv_ne_zero ha))
  have hq := real_cube_of_signed_quotient a b ha hb
  generalize hq0 : b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ ((3 : ℝ)⁻¹))⁻¹ = q at hq ⊢
  have hd := cubic_line_divisor_ne_zero a b c d q (Real.sqrt 3) hq (Real.sq_sqrt (by norm_num))
    (by convert ht using 1 <;> ring)
  have hd' : (1 + Real.sqrt 3) * d + -(c * q) ≠ 0 := by simpa only [sub_eq_add_neg] using hd
  have hscale : (((b * a⁻¹) ^ 2) ^ ((3 : ℝ)⁻¹)) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  repeat' apply And.intro
  all_goals try (solve | assumption | simp_all)
  simp only [neg_mul, one_mul]
  generalize Real.sqrt (a + b * x ^ 3) = u at hr ⊢
  generalize hD : (1 + Real.sqrt 3) * d + -(c * q) = D at hd' ⊢
  generalize hL : c + d * x = A at hz hn ⊢
  field_simp
  subst D A
  ring

/-- Use the signed real cube root without imposing a sign on `b/a`. -/
def rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot : CalculusRule := { rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted with
  id := "integration.rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) signedCubicQuotientRoot)) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) signedCubicQuotientRoot)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) signedCubicQuotientRoot)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul signedCubicQuotientRoot (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))] }

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot_holds_real : rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot.HoldsForAllExponents .real := by
  apply InterpretationLaws.real.reductionHolds_of_linear_combination (by decide)
  intro env hc x hF
  simp only [rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionWithSignedCubeRoot, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAsPrinted, rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients, List.dropLast, signedCubicQuotientRoot,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, FieldInterpretation.real, PowerExtension.real,
    Real.rpow_natCast, Real.rpow_neg_one, Real.rpow_two, mul_one, one_mul] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨_, ht, _, _, _, _, ha, hb⟩ := hc
  obtain ⟨hs, hn⟩ := hF
  have hz := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  have hp : 0 < (b * a⁻¹) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hb (inv_ne_zero ha))
  have hq := real_cube_of_signed_quotient a b ha hb
  generalize hq0 : b * a⁻¹ * (((b * a⁻¹) ^ 2) ^ ((3 : ℝ)⁻¹))⁻¹ = q at hq ⊢
  have hd := cubic_line_divisor_ne_zero a b c d q (Real.sqrt 3) hq (Real.sq_sqrt (by norm_num))
    (by convert ht using 1 <;> ring)
  have hd' : (1 + Real.sqrt 3) * d + -(c * q) ≠ 0 := by simpa only [sub_eq_add_neg] using hd
  have hscale : (((b * a⁻¹) ^ 2) ^ ((3 : ℝ)⁻¹)) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  repeat' apply And.intro
  all_goals try (solve | assumption | simp_all)
  simp only [neg_mul, one_mul]
  generalize Real.sqrt (a + b * x ^ 3) = u at hr ⊢
  generalize hD : (1 + Real.sqrt 3) * d + -(c * q) = D at hd' ⊢
  generalize hL : c + d * x = A at hz hn ⊢
  field_simp
  subst D A
  ring

end OSR.Rubi
